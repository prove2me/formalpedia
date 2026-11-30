-- Prove2me | solution 1 for GlobalTheory.LB.SheafModel.twisting_sheaf_quasicoherent_locally_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:20:32.027342+00:00
-- url     : https://prove2.me/submissions/c6e7e4b7-50fe-463b-828a-d6f08cbe5fd8

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB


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
theorem _root_.solution : (toMod (O1 R 1)).IsQuasicoherent ∧ (toMod (O1 R 1)).IsLocallyFree :=
  ⟨isQuasicoherent_toMod (O1_isLB R 1), isLocallyFree_toMod (O1_isLB R 1)⟩
end GlobalTheory.LB.SheafModel
