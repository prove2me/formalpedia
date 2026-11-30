-- Prove2me | solution 1 for GlobalTheory.LB.SheafModel.nonempty_iso_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:23.369064+00:00
-- url     : https://prove2.me/submissions/20ea756b-f2c1-4868-b8ba-f7a91f37fed2

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
import Theorems.hex_5d.hex_ac.Thm_GlobalTheory_LB_SheafModel_exists_gen_of_iso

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
namespace GlobalTheory.LB.SheafModel
theorem _root_.solution (hL : L.IsLB) :
    Nonempty (unitMod X ≅ toMod L) ↔ ∃ t : LB.Gen L, t.IsGen :=
  ⟨fun ⟨e⟩ => exists_gen_of_iso hL e, fun ⟨t, ht⟩ => ⟨unitIso hL t ht⟩⟩
end GlobalTheory.LB.SheafModel
