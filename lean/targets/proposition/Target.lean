import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.TensorProduct.Map

open scoped TensorProduct

/-- An evolution algebra has commutative bilinear multiplication and a natural basis. -/
def KMVQuestion12Tensor.IsEvolutionAlgebra {K V : Type} [Field K]
    [AddCommGroup V] [Module K V] (μ : V →ₗ[K] V →ₗ[K] V) : Prop :=
  (∀ x y, μ x y = μ y x) ∧
    ∃ (ι : Type) (b : Module.Basis ι K V), ∀ i j, i ≠ j → μ (b i) (b j) = 0

/-- Restrict a bilinear multiplication to a multiplication-closed subspace. -/
noncomputable def KMVQuestion12Tensor.inheritedProduct {K V : Type} [Field K]
    [AddCommGroup V] [Module K V] (μ : V →ₗ[K] V →ₗ[K] V) (S : Submodule K V)
    (closed : ∀ (x y : V), x ∈ S → y ∈ S → μ x y ∈ S) :
    S →ₗ[K] S →ₗ[K] S :=
  (μ.domRestrict₁₂ S S).codRestrict₂ S.subtype Subtype.val_injective
    (fun x y => ⟨⟨μ x.val y.val, closed x.val y.val x.property y.property⟩, rfl⟩)

/-- Heredity requires every subalgebra to have a natural basis for its inherited product. -/
def KMVQuestion12Tensor.Hereditary {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) : Prop :=
  ∀ (S : Submodule K V) (closed : ∀ (x y : V), x ∈ S → y ∈ S → μ x y ∈ S),
    KMVQuestion12Tensor.IsEvolutionAlgebra (KMVQuestion12Tensor.inheritedProduct μ S closed)

/-- The tensor product multiplication is the bilinear extension of the pure tensor law. -/
def KMVQuestion12Tensor.tensorProduct {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (μ : V →ₗ[K] V →ₗ[K] V) (ν : W →ₗ[K] W →ₗ[K] W) :
    (V ⊗[K] W) →ₗ[K] (V ⊗[K] W) →ₗ[K] (V ⊗[K] W) :=
  TensorProduct.map₂ μ ν

/-- The affirmative tensor-product assertion of arXiv:2610.22248v1, Question 12. -/
def wishpool_target_prop : Prop :=
  ∀ (K : Type) [Field K] (m n : ℕ)
    (μ : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] (Fin m → K))
    (ν : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)),
    KMVQuestion12Tensor.IsEvolutionAlgebra μ → KMVQuestion12Tensor.IsEvolutionAlgebra ν →
      KMVQuestion12Tensor.Hereditary μ → KMVQuestion12Tensor.Hereditary ν →
        KMVQuestion12Tensor.Hereditary (KMVQuestion12Tensor.tensorProduct μ ν)
