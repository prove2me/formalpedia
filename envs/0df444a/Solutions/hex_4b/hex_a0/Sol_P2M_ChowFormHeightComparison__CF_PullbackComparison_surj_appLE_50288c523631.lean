-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_PullbackComparison_surj_appLE_50288c523631
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:42:15.909292+00:00
-- url     : https://prove2.me/submissions/b97621fe-b062-4cec-b51b-0afc2a99aa96

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_9d.hex_08.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ResGAppLE
import Theorems.hex_cb.hex_99.Thm_GlobalTheory_cohOn_app_surjective
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF
open ChowFormHeightComparison₂.CF.PullbackComparison
variable {Y Z : Scheme.{0}} (i : Y ⟶ Z)
namespace ChowFormHeightComparison₂.CF.PullbackComparison
theorem _root_.solution [IsClosedImmersion i] {U : Z.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (e : V = i ⁻¹ᵁ U) :
    Function.Surjective (i.appLE U V e.le).hom := by
  subst e
  rw [Scheme.Hom.appLE_eq_app]
  exact i.app_surjective U hU
end ChowFormHeightComparison₂.CF.PullbackComparison
