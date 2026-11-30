-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.Hom.intCast_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:53:58.879188+00:00
-- url     : https://prove2.me/submissions/b3879fb6-3e8d-44ad-a755-64ec3eb377b5

import Mathlib
import Definitions.hex_e0.hex_ce.Def_GroundTheory_LocalFields_FormalGroups_Inverse
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Theorems.hex_2b.hex_b3.Thm_GroundTheory_LocalField_FormalGroup_Hom_neg_apply
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open MvPowerSeries
variable {R : Type*} [CommRing R]
variable {F G H : FormalGroup R}
open GroundTheory.LocalField.FormalGroup.Hom
variable [F.IsComm]
namespace GroundTheory.LocalField.FormalGroup.Hom
theorem _root_.solution (n : ℤ) {σ : Type*} (x : F.Point σ) : (n : Hom F F).apply x = n • x := by
  induction n using Int.induction_on with
  | zero => rw [Int.cast_zero, zero_apply, zero_zsmul]
  | succ n ih => rw [Int.cast_add, Int.cast_one, add_apply, ih, one_apply, add_zsmul, one_zsmul]
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg, add_apply, neg_apply, ih, one_apply,
      sub_zsmul, one_zsmul]
end GroundTheory.LocalField.FormalGroup.Hom
