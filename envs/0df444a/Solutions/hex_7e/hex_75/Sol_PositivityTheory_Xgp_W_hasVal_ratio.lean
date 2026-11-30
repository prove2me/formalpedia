-- Prove2me | solution 1 for PositivityTheory.Xgp.W.hasVal_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:52:54.180921+00:00
-- url     : https://prove2.me/submissions/1cddc5b0-1209-4023-87ca-f45d4b873317

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Theorems.hex_91.hex_e8.Thm_PositivityTheory_Xgp_W_isMultiHomog_X
import Theorems.hex_a0.hex_b0.Thm_PositivityTheory_Xgp_W_hasVal_form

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
theorem _root_.solution (hz : IsPt y z) {k : K} (m c : ι k) (hc : z ⟨k, c⟩ ≠ 0) :
    HasVal y z (y ⟨k, m⟩ / y ⟨k, c⟩) (z ⟨k, m⟩ / z ⟨k, c⟩) := by
  simpa using hasVal_form hz (isMultiHomog_X ⟨k, m⟩) (isMultiHomog_X ⟨k, c⟩) (by rwa [aeval_X])
end PositivityTheory.Xgp.W
