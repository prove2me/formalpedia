-- Prove2me | solution 1 for ChainMapGadgets.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:21:37.95492+00:00
-- url     : https://prove2.me/submissions/8f13d77b-2d3a-4210-b6b5-1b685af9634e

import Mathlib
import Definitions.hex_fa.hex_b5.Def_ChainMapGadgets_ChainMap

set_option autoImplicit false

open Matrix

open ChainMapGadgets

theorem solution (A B : CSSCode) (γ2 : Matrix (Fin A.rZ) (Fin B.rZ) (ZMod 2))
    (γ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) (γ0 : Matrix (Fin A.rX) (Fin B.rX) (ZMod 2))
    (hγ : (γ2, γ1, γ0) ∈ HomCh B A) :
    (∀ v ∈ B.cycles, γ1 *ᵥ v ∈ A.cycles) ∧
      (∀ v ∈ B.boundaries, γ1 *ᵥ v ∈ A.boundaries) ∧
      ∃ f : B.H1 →ₗ[ZMod 2] A.H1,
        ∀ (v : Fin B.n → ZMod 2) (hv : v ∈ B.cycles) (hw : γ1 *ᵥ v ∈ A.cycles),
          f (Submodule.Quotient.mk ⟨v, hv⟩) = Submodule.Quotient.mk ⟨γ1 *ᵥ v, hw⟩ := by
  have h2 : A.HZᵀ * γ2 = γ1 * B.HZᵀ := hγ.1
  have h1 : A.HX * γ1 = γ0 * B.HX := hγ.2
  have hcyc : ∀ v ∈ B.cycles, γ1 *ᵥ v ∈ A.cycles := by
    intro v hv
    simp only [CSSCode.cycles, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hbd : ∀ v ∈ B.boundaries, γ1 *ᵥ v ∈ A.boundaries := by
    intro v hv
    simp only [CSSCode.boundaries, LinearMap.mem_range, Matrix.mulVecLin_apply] at hv ⊢
    obtain ⟨w, rfl⟩ := hv
    exact ⟨γ2 *ᵥ w, by rw [Matrix.mulVec_mulVec, h2, ← Matrix.mulVec_mulVec]⟩
  refine ⟨hcyc, hbd, ?_⟩
  let g : B.cycles →ₗ[ZMod 2] A.cycles :=
    ((Matrix.mulVecLin γ1).comp B.cycles.subtype).codRestrict A.cycles
      (fun v => hcyc v.1 v.2)
  have hle : B.boundaries.comap B.cycles.subtype ≤
      (A.boundaries.comap A.cycles.subtype).comap g := by
    intro v hv
    simp only [Submodule.mem_comap, Submodule.coe_subtype] at hv ⊢
    exact hbd v.1 hv
  refine ⟨Submodule.mapQ _ _ g hle, ?_⟩
  intro v hv hw
  rfl
