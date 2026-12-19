-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.mult_eq_of_approx_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:09:31.103874+00:00
-- url     : https://prove2.me/submissions/a716e5c1-71ee-465c-a216-e16efbae0b1a

import Mathlib
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Definitions.hex_32.hex_a4.Def_GroundTheory_PAdicHodge_ExtRobbaBezout
import Definitions.hex_49.hex_4a.Def_GroundTheory_PAdicHodge_PtEvalPtProdEqZeroOfMem
import Theorems.hex_18.hex_5b.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_coeAnn
import Theorems.hex_00.hex_e9.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_eq_of_sub_lt
import Theorems.hex_8e.hex_0a.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_sub_le
import Theorems.hex_98.hex_59.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ne_zero_of_annNorm_sub_lt
import Theorems.hex_d4.hex_af.Thm_GroundTheory_PAdicHodge_TeichLift_idx_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0} [CompleteSpace L] [IsAlgClosed L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {v : T.Ann ρ0 σ0} {c c' : T.Econ ρ0}
    (hc : ∀ s, T.annNorm ρ0 σ0 s (v - T.coeAnn c) < T.annNorm ρ0 σ0 s v)
    (hc' : ∀ s, T.annNorm ρ0 σ0 s (v - T.coeAnn c') < T.annNorm ρ0 σ0 s v) {r : ℝ} (hr : (σ0 : ℝ) < r)
    (hrρ : r < ρ0) : T.mult (c : T.RobbaExt ρ0) r = T.mult (c' : T.RobbaExt ρ0) r := by
  have hc0 := T.coe_ne_zero_of_annNorm_sub_lt (annIn ρ0 σ0) (hc _)
  have hc'0 := T.coe_ne_zero_of_annNorm_sub_lt (annIn ρ0 σ0) (hc' _)
  have hr0 : 0 < r := σ0.2.1.trans hr
  have key : ∀ σ : Set.Ioc (0 : ℝ) ρ0, r ≤ σ → (σ : ℝ) ≤ ρ0 →
      gaussNorm (T.coeffB ((c' : T.B) - c)) σ < gaussNorm (T.coeffB (c : T.B)) σ := by
    intro σ h1 h2
    set s : AnnRad ρ0 σ0 := ⟨σ, hr.le.trans h1, h2⟩
    have e1 : gaussNorm (T.coeffB ((c' : T.B) - c)) σ = T.annNorm ρ0 σ0 s (T.coeAnn c' - T.coeAnn c) := by
      rw [← map_sub, annNorm_coeAnn]; rfl
    have e2 : gaussNorm (T.coeffB (c : T.B)) σ = T.annNorm ρ0 σ0 s (T.coeAnn c) := by
      rw [annNorm_coeAnn]
    rw [e1, e2, T.annNorm_eq_of_sub_lt (hc s)]
    have e3 : T.coeAnn c' - T.coeAnn c = (v - T.coeAnn c) - (v - T.coeAnn c') := by ring
    rw [e3]
    exact (T.annNorm_sub_le s _ _).trans_lt (max_lt (hc s) (hc' s))
  obtain ⟨hl, hh⟩ := T.idx_eq_of_lt (c := c) (c' := c') hr0 hrρ le_rfl key
  have h : 0 < r ∧ r < ρ0 := ⟨hr0, hrρ⟩
  rw [mult, mult, (T.idx_coe hc0 h).1, (T.idx_coe hc0 h).2, (T.idx_coe hc'0 h).1, (T.idx_coe hc'0 h).2,
    hl, hh]
end GroundTheory.PAdicHodge.TeichLift
