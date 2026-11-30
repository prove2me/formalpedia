-- Prove2me | solution 1 for GroundTheory.FunctionField.Place.exists_ord_pos_forall_ord_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:46:45.730129+00:00
-- url     : https://prove2.me/submissions/56cf8823-2247-4591-95d9-28990e9eea0b

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Theorems.hex_ec.hex_c5.Thm_GroundTheory_FunctionField_Place_ord_add_of_lt
import Theorems.hex_9b.hex_fb.Thm_GroundTheory_FunctionField_Place_ne_zero_of_ord_ne_zero
import Theorems.hex_4b.hex_4d.Thm_GroundTheory_FunctionField_Place_eq_of_le
import Theorems.hex_c1.hex_70.Thm_GroundTheory_FunctionField_Place_exists_ord_eq_one
import Theorems.hex_4a.hex_f9.Thm_GroundTheory_FunctionField_Place_min_le_ord_add
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_32.hex_1d.Thm_GroundTheory_FunctionField_Place_ord_div
import Theorems.hex_a4.hex_db.Thm_GroundTheory_FunctionField_Place_ord_nonneg_iff
import Theorems.hex_a7.hex_c1.Thm_GroundTheory_FunctionField_Place_ord_pow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open GroundTheory.FunctionField.Place
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
namespace GroundTheory.FunctionField.Place
theorem _root_.solution (v : Place k K) (S : Finset (Place k K)) (hv : v ∉ S) :
    ∃ u : K, u ≠ 0 ∧ 0 < v.ord u ∧ ∀ w ∈ S, w.ord u < 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨π, hπ⟩ := v.exists_ord_eq_one
    exact ⟨π, v.ne_zero_of_ord_ne_zero (by omega), by omega, by simp⟩
  | insert w S hwS ih =>
    rw [Finset.mem_insert, not_or] at hv
    obtain ⟨y, hy0, hyv, hyS⟩ := ih hv.2

    obtain ⟨y₁, hy₁v, hy₁w⟩ := SetLike.not_le_iff_exists.1 fun h => hv.1 (eq_of_le h)
    obtain ⟨y₂, hy₂w, hy₂v⟩ := SetLike.not_le_iff_exists.1 fun h => hv.1 (eq_of_le h).symm
    have hy₁0 : y₁ ≠ 0 := fun h => hy₁w (h ▸ w.ring.zero_mem)
    have hy₂0 : y₂ ≠ 0 := fun h => hy₂v (h ▸ v.ring.zero_mem)
    have h1 := (v.ord_nonneg_iff hy₁0).2 hy₁v
    have h2 : v.ord y₂ < 0 := not_le.1 fun h => hy₂v ((v.ord_nonneg_iff hy₂0).1 h)
    have h3 : w.ord y₁ < 0 := not_le.1 fun h => hy₁w ((w.ord_nonneg_iff hy₁0).1 h)
    have h4 := (w.ord_nonneg_iff hy₂0).2 hy₂w
    set z := y₁ / y₂ with hz
    have hz0 : z ≠ 0 := div_ne_zero hy₁0 hy₂0
    have hzv : 0 < v.ord z := by rw [hz, v.ord_div hy₁0 hy₂0]; omega
    have hzw : w.ord z < 0 := by rw [hz, w.ord_div hy₁0 hy₂0]; omega
    by_cases hyw : w.ord y < 0
    · refine ⟨y, hy0, hyv, ?_⟩
      intro w' hw'
      rw [Finset.mem_insert] at hw'
      rcases hw' with rfl | hw'
      · exact hyw
      · exact hyS w' hw'
    push Not at hyw
    set r : ℕ := 1 + ∑ w' ∈ S, (w'.ord y).natAbs with hr
    have hzr0 : z ^ r ≠ 0 := pow_ne_zero _ hz0
    have hordr : ∀ w' : Place k K, w'.ord (z ^ r) = r * w'.ord z := fun w' => w'.ord_pow z r
    have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast Nat.le_add_right 1 _
    have hw := w.ord_add_of_lt hzr0 hy0 (by
      rw [hordr]
      have := mul_neg_of_pos_of_neg (show (0 : ℤ) < r by omega) hzw
      omega)
    refine ⟨z ^ r + y, hw.1, ?_, ?_⟩
    · refine lt_of_lt_of_le (lt_min ?_ hyv) (v.min_le_ord_add hzr0 hy0 hw.1)
      rw [hordr]; exact mul_pos (by omega) hzv
    · intro w' hw'
      rw [Finset.mem_insert] at hw'
      rcases hw' with rfl | hw'
      · rw [hw.2, hordr]; exact mul_neg_of_pos_of_neg (by omega) hzw
      · have hyw' := hyS w' hw'
        have habs : ((w'.ord y).natAbs : ℤ) < r := by
          have h' := Finset.single_le_sum (f := fun w'' : Place k K => (w''.ord y).natAbs)
            (fun _ _ => Nat.zero_le _) hw'
          have h'' : (w'.ord y).natAbs < r := by rw [hr]; omega
          exact_mod_cast h''
        rcases le_or_gt 0 (w'.ord z) with hzw' | hzw'
        · have h := w'.ord_add_of_lt hy0 hzr0 (by
            rw [hordr]
            have := mul_nonneg (show (0 : ℤ) ≤ r by omega) hzw'
            omega)
          rw [add_comm, h.2]; exact hyw'
        · have h := w'.ord_add_of_lt hzr0 hy0 (by
            rw [hordr]
            have := mul_le_mul_of_nonneg_left (show w'.ord z ≤ -1 by omega)
              (show (0 : ℤ) ≤ r by omega)
            omega)
          rw [h.2, hordr]; exact mul_neg_of_pos_of_neg (by omega) hzw'
end GroundTheory.FunctionField.Place
