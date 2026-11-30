-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FibPt.CovSq.null_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:21:18.694627+00:00
-- url     : https://prove2.me/submissions/6eb5cb27-c5e9-4009-b7c4-a247e306d210

import Mathlib
import Definitions.hex_21.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContDiffAtFrameEntry
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_ac.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MobiusChangeOfVariablesPair
import Theorems.hex_39.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_CovSq_det_eq
import Theorems.hex_cf.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_CovSq_null_affine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FibPt GlobalTheory.CompanionTheory.Ar.PB.FibPt.CovSq
variable (g : Matrix (Fin 2) (Fin 2) ℂ)
variable {g}
namespace GlobalTheory.CompanionTheory.Ar.PB.FibPt.CovSq
theorem _root_.solution (hg : IsUnit g.det) : volume (dom g)ᶜ = 0 := by
  have hne : g 0 0 ≠ 0 ∨ g 0 1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hg.ne_zero
    rw [GlobalTheory.CompanionTheory.Ar.PB.FibPt.CovSq.det_eq, h.1, h.2]
    ring
  refine measure_mono_null (fun a ha => ?_) (GlobalTheory.CompanionTheory.Ar.PB.FibPt.CovSq.null_affine hne)
  have ha' : ¬ (g 0 0 + g 0 1 * a ≠ 0) := ha
  exact not_not.1 ha'
end GlobalTheory.CompanionTheory.Ar.PB.FibPt.CovSq
