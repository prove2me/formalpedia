-- Prove2me | solution 1 for RepGQML.no_mixing
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:38:20.286179+00:00
-- url     : https://prove2.me/submissions/9e5d97f6-a887-4912-b70f-6278f52d38dd

import Mathlib
import Definitions.hex_2b.hex_6a.Def_RepGQML_AreEquivalent

open RepGQML

namespace P2M_7b52f8cc

open scoped TensorProduct

/-- Schur: an equivariant map between inequivalent irreducibles vanishes. -/
lemma schur_zero {G V V' : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] (ρ : Representation ℂ G V) (σ : Representation ℂ G V')
    (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible) (hne : ¬ AreEquivalent ρ σ)
    (f : V →ₗ[ℂ] V') (hf : ∀ g v, f (ρ g v) = σ g (f v)) : f = 0 := by
  have := hρ
  have := hσ
  let F : Representation.IntertwiningMap ρ σ := f.intertwiningMap_of_isIntertwiningMap ρ σ hf
  rcases Representation.IsIrreducible.bijective_or_eq_zero F with hb | h0
  · exact absurd ⟨f, fun g => by ext v; exact hf g v, hb⟩ hne
  · have : F.toLinearMap = 0 := by rw [h0]; rfl
    exact this

lemma tensor_decomp {ι V' : Type*} [Fintype ι] [AddCommGroup V'] [Module ℂ V']
    {E : Type*} [AddCommGroup E] [Module ℂ E] (b : Module.Basis ι ℂ E) (y : E ⊗[ℂ] V') :
    y = ∑ i, b i ⊗ₜ ((TensorProduct.lid ℂ V').toLinearMap ∘ₗ
      TensorProduct.map (b.coord i) LinearMap.id) y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x v =>
    have h : ∀ i, b i ⊗ₜ[ℂ] ((TensorProduct.lid ℂ V').toLinearMap ∘ₗ
        TensorProduct.map (b.coord i) LinearMap.id) (x ⊗ₜ[ℂ] v) = (b.repr x i • b i) ⊗ₜ[ℂ] v := by
      intro i
      rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
        TensorProduct.lid_tmul, LinearMap.id_apply, Module.Basis.coord_apply,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [Finset.sum_congr rfl (fun i _ => h i), ← TensorProduct.sum_tmul, b.sum_repr]
  | add x y hx hy =>
    have h : ∀ i, b i ⊗ₜ[ℂ] ((TensorProduct.lid ℂ V').toLinearMap ∘ₗ
        TensorProduct.map (b.coord i) LinearMap.id) (x + y) =
        b i ⊗ₜ[ℂ] ((TensorProduct.lid ℂ V').toLinearMap ∘ₗ
        TensorProduct.map (b.coord i) LinearMap.id) x +
        b i ⊗ₜ[ℂ] ((TensorProduct.lid ℂ V').toLinearMap ∘ₗ
        TensorProduct.map (b.coord i) LinearMap.id) y := by
      intro i
      rw [map_add, TensorProduct.tmul_add]
    rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, ← hx, ← hy]

lemma coord_comm {ι V' : Type*} [AddCommGroup V'] [Module ℂ V']
    {E : Type*} [AddCommGroup E] [Module ℂ E] (b : Module.Basis ι ℂ E) (i : ι)
    (s : V' →ₗ[ℂ] V') (y : E ⊗[ℂ] V') :
    ((TensorProduct.lid ℂ V').toLinearMap ∘ₗ TensorProduct.map (b.coord i) LinearMap.id)
      (TensorProduct.map LinearMap.id s y) =
    s (((TensorProduct.lid ℂ V').toLinearMap ∘ₗ TensorProduct.map (b.coord i) LinearMap.id) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x v => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end P2M_7b52f8cc

open scoped TensorProduct in
theorem solution {G V V' : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] (ρ : Representation ℂ G V) (σ : Representation ℂ G V')
    (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible) (hne : ¬ AreEquivalent ρ σ) (m m' : ℕ)
    (T : EuclideanSpace ℂ (Fin m) ⊗[ℂ] V →ₗ[ℂ] EuclideanSpace ℂ (Fin m') ⊗[ℂ] V')
    (hT : ∀ g : G, T ∘ₗ TensorProduct.map LinearMap.id (ρ g) =
      TensorProduct.map LinearMap.id (σ g) ∘ₗ T) :
    T = 0 := by
  let b := (EuclideanSpace.basisFun (Fin m') ℂ).toBasis
  apply TensorProduct.ext'
  intro x v
  rw [LinearMap.zero_apply, P2M_7b52f8cc.tensor_decomp b (T (x ⊗ₜ v))]
  apply Finset.sum_eq_zero
  intro i _
  let L : EuclideanSpace ℂ (Fin m') ⊗[ℂ] V' →ₗ[ℂ] V' :=
    (TensorProduct.lid ℂ V').toLinearMap ∘ₗ TensorProduct.map (b.coord i) LinearMap.id
  let f : V →ₗ[ℂ] V' := L ∘ₗ T ∘ₗ TensorProduct.mk ℂ _ V x
  have hf : ∀ g v, f (ρ g v) = σ g (f v) := by
    intro g w
    have h1 : T (x ⊗ₜ ρ g w) = TensorProduct.map LinearMap.id (σ g) (T (x ⊗ₜ w)) := by
      have := LinearMap.congr_fun (hT g) (x ⊗ₜ w)
      simpa using this
    simp only [f, LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply]
    rw [h1]
    exact P2M_7b52f8cc.coord_comm b i (σ g) _
  have hf0 := P2M_7b52f8cc.schur_zero ρ σ hρ hσ hne f hf
  have : L (T (x ⊗ₜ v)) = 0 := by
    have := LinearMap.congr_fun hf0 v
    simpa [f] using this
  change b i ⊗ₜ L (T (x ⊗ₜ v)) = 0
  rw [this, TensorProduct.tmul_zero]
