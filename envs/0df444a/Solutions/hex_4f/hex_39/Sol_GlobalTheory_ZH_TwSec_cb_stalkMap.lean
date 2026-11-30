-- Prove2me | solution 1 for GlobalTheory.ZH.TwSec.cb_stalkMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:42:13.989574+00:00
-- url     : https://prove2.me/submissions/e15e30db-235d-4b7d-9cd2-9dd73ff1c969

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
import Theorems.hex_c5.hex_db.Thm_GlobalTheory_ZH_TwSec_gm_stalkMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TwSec
variable {S Z : Scheme.{0}} (E : SplitExt S)
namespace GlobalTheory.ZH.TwSec
theorem _root_.solution (χ : E.X) (r : Z ⟶ E.B.left) (z : Z) (j j' : E.ChartIdx) (h : r z ∈ E.chart j)
    (h' : r z ∈ E.chart j') :
    cb E χ r z j j' = Units.map (r.stalkMap z).hom.toMonoidHom (cb E χ (𝟙 _) (r z) j j') := by
  rw [cb, cb, map_prod]
  exact Finset.prod_congr rfl fun k _ => by
    rw [map_zpow, tr, gm_stalkMap r z (_ ⊓ _) ⟨E.chart_le j k h, E.chart_le j' k h'⟩]
end GlobalTheory.ZH.TwSec
