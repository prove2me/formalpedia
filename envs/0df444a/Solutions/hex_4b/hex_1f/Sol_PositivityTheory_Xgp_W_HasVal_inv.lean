-- Prove2me | solution 1 for PositivityTheory.Xgp.W.HasVal.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:44:37.068797+00:00
-- url     : https://prove2.me/submissions/5673d762-6fc6-41ef-910b-a93d394e1a63

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Theorems.hex_f5.hex_f8.Thm_PositivityTheory_Xgp_W_HasVal_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
variable {y : (Σ k, ι k) → Φ} {z : (Σ k, ι k) → L}
namespace PositivityTheory.Xgp.W
namespace HasVal
theorem _root_.solution (hz : IsPt y z) {s : Φ} {v : L} (hv : HasVal y z s v) (hv0 : v ≠ 0) : HasVal y z s⁻¹ v⁻¹ := by
  have hs := hv.ne_zero hz hv0
  obtain ⟨d, g, h, hg, hh, h0, e, ev⟩ := hv
  refine ⟨d, h, g, hh, hg, by rw [ev]; exact mul_ne_zero hv0 h0, ?_, ?_⟩
  · rw [e, inv_mul_cancel_left₀ hs]
  · rw [ev, inv_mul_cancel_left₀ hv0]
end HasVal
end PositivityTheory.Xgp.W
