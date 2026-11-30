-- Prove2me | solution 1 for SumsDifferences.ClosedForm.card_sub_le_rpow_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:08:01.079023+00:00
-- url     : https://prove2.me/submissions/03a09a3a-41d7-4139-b2ee-79f746da5bf6

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Theorems.hex_f8.hex_56.Thm_SumsDifferences_ClosedForm_log_card_le_of_coupling_closed
public import Theorems.hex_a0.hex_75.Thm_SumsDifferences_CoupledEntropy_exists_coupling


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.ClosedForm
open CoupledEntropy CoupledForms
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.ClosedForm
theorem _root_.solution (X Y : Finset G) :
    (#(X - Y) : ℝ) ≤ (#(X + Y) : ℝ) ^ lamInf := by
  have hE := Real.exp_one_gt_d9
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp only [Finset.empty_sub, Finset.card_empty, Nat.cast_zero]; positivity
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp only [Finset.sub_empty, Finset.card_empty, Nat.cast_zero]; positivity
  have hd : (0 : ℝ) < #(X - Y) := by exact_mod_cast (hX.sub hY).card_pos
  have hs : (0 : ℝ) < #(X + Y) := by exact_mod_cast (hX.add hY).card_pos
  rw [Real.le_rpow_iff_log_le hd hs]
  obtain ⟨Γ, hΓXY, hcard, hinj⟩ := exists_coupling X Y
  have hΓ : Γ.Nonempty := by
    rw [← Finset.card_pos, hcard, Finset.card_pos]
    exact hX.sub hY
  have key := log_card_le_of_coupling_closed hΓ hinj hΓXY
  rw [hcard] at key
  unfold lamInf
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith
end SumsDifferences.ClosedForm
