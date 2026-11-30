-- Prove2me | solution 1 for GlobalTheory.LB.SheafModel.negOne_isLB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:32:36.522973+00:00
-- url     : https://prove2.me/submissions/2fde41fd-73b7-4dd7-af0d-aa061e046f23

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.LB GlobalTheory.LB.SheafModel
variable {X : Scheme.{0}} {L : LB X}
open GlobalTheory.ProjSpace
variable (R : Type) [CommRing R] [IsDomain R]
omit [IsDomain R]
namespace GlobalTheory.LB.SheafModel
theorem _root_.solution : (negOne R).IsLB :=
  twoChart_isLB (by
    rw [← iSup_chart R 1]
    refine le_antisymm (sup_le (le_iSup (chart R 1) 0) (le_iSup (chart R 1) 1)) (iSup_le ?_)
    intro i
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right) _
end GlobalTheory.LB.SheafModel
