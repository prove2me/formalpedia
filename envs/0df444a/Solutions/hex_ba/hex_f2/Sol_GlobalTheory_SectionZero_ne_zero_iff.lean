-- Prove2me | solution 1 for GlobalTheory.SectionZero.ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:22.560652+00:00
-- url     : https://prove2.me/submissions/144827a4-36f0-4266-980a-217e99b46de1

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryComplementOpenDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.AnForm.M
noncomputable section
open GlobalTheory GlobalTheory.SectionZero
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]
namespace GlobalTheory.SectionZero
theorem _root_.solution (A : FinHolAtlas D Y) {L : LocPot Y} {s : Y → Y → ℂ} (hs : IsSection A L s)
    {y₀ y : Y} (hy : y ∈ L.U y₀) : s y y ≠ 0 ↔ s y₀ y ≠ 0 := by
  have h := hs.2 y₀ y y ⟨hy, L.mem_U y⟩
  constructor <;> intro hne h0
  · rw [h0, norm_zero, zero_mul] at h
    exact hne (norm_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right (Real.exp_pos _).ne'))
  · rw [h0, norm_zero, zero_mul] at h
    exact hne (norm_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (Real.exp_pos _).ne'))
end GlobalTheory.SectionZero
