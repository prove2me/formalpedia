-- Prove2me | solution 1 for GlobalTheory.LB.exists_isGen_iff_free_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:22:11.934912+00:00
-- url     : https://prove2.me/submissions/77272d73-1fd0-40ff-acb3-dfe7295b4c2b

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_47.hex_58.Thm_GlobalTheory_LB_exists_isGen_iff_isFrame
import Theorems.hex_eb.hex_7a.Thm_GlobalTheory_LB_exists_isFrame_iff_free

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.LB
variable {X : Scheme.{0}}
variable {F : X.Modules} {U : X.Opens} {L M : LB X}
namespace GlobalTheory.LB
theorem _root_.solution [IsAffine X] (hL : L.IsLB) :
    (∃ t : LB.Gen L, t.IsGen) ↔ Module.Free Γ(X, ⊤) (LB.Sec L) := by
  rw [exists_isGen_iff_isFrame hL, exists_isFrame_iff_free hL (isAffineOpen_top X)]
  exact ⟨fun _ => .of_equiv (globalEquiv L), fun _ => .of_equiv (globalEquiv L).symm⟩
end GlobalTheory.LB
