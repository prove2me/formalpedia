-- Prove2me | solution 1 for GlobalTheory.LB.SheafModel.isEmpty_of_isLB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:18:05.568393+00:00
-- url     : https://prove2.me/submissions/4ecd66fe-6f5f-4daf-8102-b6e4c795fa41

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
namespace GlobalTheory.LB.SheafModel
theorem _root_.solution [IsEmpty L.ι] (hL : L.IsLB) : IsEmpty X :=
  ⟨fun x => by
    obtain ⟨i, -⟩ := Opens.mem_iSup.1 (hL.cover.ge (Set.mem_univ x))
    exact isEmptyElim i⟩
end GlobalTheory.LB.SheafModel
