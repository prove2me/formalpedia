-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.iotaN_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:23:19.004535+00:00
-- url     : https://prove2.me/submissions/14a83603-6c81-4dab-81e3-b46c0158178b

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
import Theorems.hex_ac.hex_56.Thm_GroundTheory_Arith_Abelian_iotaN_of_le
import Theorems.hex_ec.hex_08.Thm_GroundTheory_Arith_Abelian_iotaN_of_lt
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsDiscreteValuationRing
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {n : ℕ} {a b : ℕ∞} (htie : a = b → 2 * a = n) :
    iotaN n b a = -iotaN n a b := by
  rcases lt_trichotomy a b with h | h | h
  · rw [iotaN_of_le h.le, iotaN_of_lt h, neg_neg]
  · subst h
    rw [iotaN_of_le le_rfl, eq_neg_iff_add_eq_zero]
    have h2 := htie rfl
    have ha : a ≠ ⊤ := by rintro rfl; simp at h2
    lift a to ℕ using ha
    simp only [ENat.toNat_natCast]
    rw [← Nat.cast_add, ← two_mul]
    have : 2 * a = n := by exact_mod_cast h2
    rw [this, ZMod.natCast_self]
  · rw [iotaN_of_lt h, iotaN_of_le h.le]
end GroundTheory.Arith.Abelian
