-- Prove2me | solution 1 for PositivityTheory.Xgp.W.fibreBlock_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T23:02:53.30485+00:00
-- url     : https://prove2.me/submissions/70675083-4c07-42a0-8efb-c09ea54b3eea

import Mathlib
import Definitions.hex_43.hex_15.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
import Definitions.hex_51.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PProjBundleFibre
import Definitions.hex_d7.hex_67.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsPositivePeriodLine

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
attribute [local instance 2000] PositivityTheory.Xgp.W.intAlg4
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph.GenIdeal GlobalTheory.CompanionTheory.Ar.PB.WSq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace PositivityTheory.Xgp.W
theorem _root_.solution (k k' : FibreBlock (some : K → Option K)) : k = k' := by
  rcases k with ⟨_ | k, hk⟩
  · rcases k' with ⟨_ | k', hk'⟩
    · rfl
    · exact absurd ⟨k', rfl⟩ hk'
  · exact absurd ⟨k, rfl⟩ hk
end PositivityTheory.Xgp.W
