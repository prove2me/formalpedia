-- Prove2me | solution 1 for PositivityTheory.KB.NaturalTheta.th_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:27:16.080988+00:00
-- url     : https://prove2.me/submissions/fe43c892-82b3-4646-b1be-23aab28d76c6

import Mathlib
import Definitions.hex_66.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_ThEqZeroIff
import Theorems.hex_ca.hex_e2.Thm_PositivityTheory_KB_NaturalTheta_th_jz
import Theorems.hex_34.hex_78.Thm_PositivityTheory_KB_NaturalTheta_exists_jz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.NaturalTheta
variable {C2 C1 C0 H V2 V1 V0 : Type} [AddCommGroup C2] [AddCommGroup C1] [AddCommGroup C0]
  [AddCommGroup H] [Module ℤ H]
  [AddCommGroup V2] [AddCommGroup V1] [AddCommGroup V0]
  [Module ℝ V2] [Module ℝ V1] [Module ℝ V0]
  (d1 : C2 →ₗ[ℤ] C1) (d0 : C1 →ₗ[ℤ] C0) (p : LinearMap.ker d0 →ₗ[ℤ] H)
  (e2 : ℝ ⊗[ℤ] C2 ≃ₗ[ℝ] V2) (e1 : ℝ ⊗[ℤ] C1 ≃ₗ[ℝ] V1) (e0 : ℝ ⊗[ℤ] C0 ≃ₗ[ℝ] V0)
  (D1 : V2 →ₗ[ℝ] V1) (D0 : V1 →ₗ[ℝ] V0)
namespace PositivityTheory.KB.NaturalTheta
theorem _root_.solution (hdd : d0 ∘ₗ d1 = 0) (hker : ∀ x, p x = 0 ↔ x.1 ∈ LinearMap.range d1)
    (hp : Function.Surjective p)
    (h1 : D1 ∘ₗ e2.toLinearMap = e1.toLinearMap ∘ₗ d1.baseChange ℝ)
    (h0 : D0 ∘ₗ e1.toLinearMap = e0.toLinearMap ∘ₗ d0.baseChange ℝ) (z : LinearMap.ker D0) :
    th d0 p e1 e0 D0 h0 z = 0 ↔ z.1 ∈ LinearMap.range D1 := by
  obtain ⟨zv, hzv⟩ := z
  obtain ⟨w, hw⟩ := exists_jz d0 e1 e0 D0 h0 ⟨zv, hzv⟩
  simp only at hw
  subst hw
  rw [th_jz d0 p e1 e0 D0 h0 w hzv]
  have hmem : ∀ c, d1 c ∈ LinearMap.ker d0 := fun c => by
    rw [LinearMap.mem_ker]
    simpa using LinearMap.congr_fun hdd c
  obtain ⟨g, hg⟩ : ∃ g : C2 →ₗ[ℤ] LinearMap.ker d0, (LinearMap.ker d0).subtype ∘ₗ g = d1 :=
    ⟨d1.codRestrict _ hmem, LinearMap.subtype_comp_codRestrict _ _ _⟩
  have hgx : ∀ c, ((g c : LinearMap.ker d0) : C1) = d1 c := fun c => LinearMap.congr_fun hg c
  have hexZ : Function.Exact g p := by
    intro x
    rw [hker x]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, Subtype.ext ((hgx c).trans hc)⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, (hgx c).symm⟩
  have hexR := lTensor_exact ℝ hexZ hp
  have key : ∀ u, jz d0 e1 (g.baseChange ℝ u) = D1 (e2 u) := by
    intro u
    simp only [jz, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← LinearMap.comp_apply ((LinearMap.ker d0).subtype.baseChange ℝ),
      ← LinearMap.baseChange_comp, hg]
    have := LinearMap.congr_fun h1 u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    exact this.symm
  rw [LinearMap.baseChange_eq_ltensor, hexR w]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨e2 u, ?_⟩
    rw [← key u, LinearMap.baseChange_eq_ltensor]
  · rintro ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := e2.surjective v
    refine ⟨u, ?_⟩
    apply jz_injective d0 e1
    rw [← LinearMap.baseChange_eq_ltensor, key u, hv]
end PositivityTheory.KB.NaturalTheta
