-- Prove2me | solution 1 for RepGQML.intertwiner_eq_tensor_id
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:30:37.849274+00:00
-- url     : https://prove2.me/submissions/78d94376-e02e-4635-9bc3-f62e24c03f9b

import Mathlib
open scoped TensorProduct

theorem w14_RepGQML_intertwiner_eq_tensor_id_schur {G V : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible)
    (f : V →ₗ[ℂ] V) (hf : ∀ g, f ∘ₗ ρ g = ρ g ∘ₗ f) : ∃ c : ℂ, ∀ v, f v = c • v := by
  have := hρ
  let F : Representation.IntertwiningMap ρ ρ := ⟨f, hf⟩
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 F
  refine ⟨c, fun v => ?_⟩
  have : (algebraMap ℂ (Representation.IntertwiningMap ρ ρ) c) v = F v := by rw [hc]
  rw [Representation.IntertwiningMap.algebraMap_apply] at this
  exact this.symm

theorem w14_RepGQML_intertwiner_eq_tensor_id_gen {G V M M' ι ι' : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M'] [Fintype ι']
    (b : Module.Basis ι ℂ M) (b' : Module.Basis ι' ℂ M')
    (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible) (T : M ⊗[ℂ] V →ₗ[ℂ] M' ⊗[ℂ] V)
    (hT : ∀ g : G, T ∘ₗ TensorProduct.map LinearMap.id (ρ g) =
        TensorProduct.map LinearMap.id (ρ g) ∘ₗ T) :
    ∃ B : M →ₗ[ℂ] M', T = TensorProduct.map B LinearMap.id := by
  let π : ι' → M' ⊗[ℂ] V →ₗ[ℂ] V := fun j =>
    (TensorProduct.lid ℂ V).toLinearMap ∘ₗ TensorProduct.map (b'.coord j) LinearMap.id
  have hπ : ∀ j x y, π j (x ⊗ₜ[ℂ] y) = b'.repr x j • y := by
    intro j x y; simp [π]
  have hrec : ∀ z : M' ⊗[ℂ] V, z = ∑ j, b' j ⊗ₜ[ℂ] π j z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [hπ]
      conv_lhs => rw [← b'.sum_repr x]
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun j _ => by rw [TensorProduct.smul_tmul]
    | add x y hx hy =>
      conv_lhs => rw [hx, hy]
      simp [TensorProduct.tmul_add, Finset.sum_add_distrib]
  have hπρ : ∀ j g z, π j (TensorProduct.map LinearMap.id (ρ g) z) = ρ g (π j z) := by
    intro j g z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [hπ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hc : ∀ i j, ∃ c : ℂ, ∀ v, π j (T (b i ⊗ₜ[ℂ] v)) = c • v := by
    intro i j
    obtain ⟨c, hc⟩ := w14_RepGQML_intertwiner_eq_tensor_id_schur ρ hρ
      (π j ∘ₗ T ∘ₗ TensorProduct.mk ℂ M V (b i)) (by
        intro g; ext v
        simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
        have h1 := LinearMap.congr_fun (hT g) (b i ⊗ₜ[ℂ] v)
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply] at h1
        rw [h1, hπρ])
    exact ⟨c, fun v => hc v⟩
  choose c hc using hc
  refine ⟨b.constr ℂ (fun i => ∑ j, c i j • b' j), ?_⟩
  apply TensorProduct.ext
  apply b.ext; intro i; ext v
  simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, Module.Basis.constr_basis]
  conv_lhs => rw [hrec (T (b i ⊗ₜ[ℂ] v))]
  rw [TensorProduct.sum_tmul]
  exact Finset.sum_congr rfl fun j _ => by rw [hc, TensorProduct.smul_tmul]

theorem solution {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible) (m m' : ℕ)
    (T : EuclideanSpace ℂ (Fin m) ⊗[ℂ] V →ₗ[ℂ] EuclideanSpace ℂ (Fin m') ⊗[ℂ] V) :
    (∀ g : G, T ∘ₗ TensorProduct.map LinearMap.id (ρ g) =
        TensorProduct.map LinearMap.id (ρ g) ∘ₗ T) ↔
      ∃ B : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m'),
        T = TensorProduct.map B LinearMap.id := by
  constructor
  · intro hT
    exact w14_RepGQML_intertwiner_eq_tensor_id_gen
      (EuclideanSpace.basisFun (Fin m) ℂ).toBasis (EuclideanSpace.basisFun (Fin m') ℂ).toBasis
      ρ hρ T hT
  · rintro ⟨B, rfl⟩ g
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
    simp
