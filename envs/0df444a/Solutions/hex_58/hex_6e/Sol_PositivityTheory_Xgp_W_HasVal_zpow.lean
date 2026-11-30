-- Prove2me | solution 1 for PositivityTheory.Xgp.W.HasVal.zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:34:54.018649+00:00
-- url     : https://prove2.me/submissions/99603e2a-db21-45d4-87ed-8536cb79a55e

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Theorems.hex_4b.hex_1f.Thm_PositivityTheory_Xgp_W_HasVal_inv
import Theorems.hex_11.hex_e5.Thm_PositivityTheory_Xgp_W_HasVal_pow
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv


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
theorem _root_.solution (hz : IsPt y z) {s : Φ} {v : L} (hv : HasVal y z s v) (h0 : v ≠ 0) (n : ℤ) :
    HasVal y z (s ^ n) (v ^ n) := by
  cases n with
  | ofNat n => simpa using hv.pow n
  | negSucc n => simpa using (hv.pow (n + 1)).inv hz (pow_ne_zero _ h0)
end HasVal
end PositivityTheory.Xgp.W
