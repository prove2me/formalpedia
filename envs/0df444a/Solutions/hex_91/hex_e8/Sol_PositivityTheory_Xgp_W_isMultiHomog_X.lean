-- Prove2me | solution 1 for PositivityTheory.Xgp.W.isMultiHomog_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:33:47.263227+00:00
-- url     : https://prove2.me/submissions/2efc0754-20e1-40b4-b46b-c0e2cb28b8c0

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Theorems.hex_db.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_X_single_975289589ee1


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
namespace PositivityTheory.Xgp.W
theorem _root_.solution (p : Σ k, ι k) : IsMultiHomog (X p : MRing ι) (fun k => if k = p.1 then 1 else 0) :=
  isMultiHomog_X_single p
end PositivityTheory.Xgp.W
