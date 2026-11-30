-- Prove2me | solution 1 for GlobalTheory.LB.lbIso_iff_nonempty_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:02:45.720337+00:00
-- url     : https://prove2.me/submissions/32378c07-e10a-4f8e-8f04-2262a95937f1

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_81.hex_27.Thm_GlobalTheory_LB_existsUnique_gen_of_iso
import Theorems.hex_d6.hex_93.Thm_GlobalTheory_LB_nonempty_iso_of_lbIso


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
variable {L M : LB X}
namespace GlobalTheory.LB
theorem _root_.solution (hL : L.IsLB) (hM : M.IsLB) :
    LBIso L M ↔ Nonempty (toMod L ≅ toMod M) :=
  ⟨nonempty_iso_of_lbIso hL hM, fun ⟨φ⟩ =>
    let ⟨w, ⟨hw, _⟩, _⟩ := existsUnique_gen_of_iso hL hM φ
    ⟨w, hw⟩⟩
end GlobalTheory.LB
