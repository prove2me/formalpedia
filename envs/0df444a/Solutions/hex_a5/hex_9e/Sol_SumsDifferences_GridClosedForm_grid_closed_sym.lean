-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.grid_closed_sym
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:17.376424+00:00
-- url     : https://prove2.me/submissions/e93b454f-a176-4b0c-a34c-b3b19f7de076

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Theorems.hex_98.hex_cf.Thm_SumsDifferences_GridClosedForm_Z_nonneg
public import Theorems.hex_3a.hex_04.Thm_SumsDifferences_GridClosedForm_Z_succ_le
public import Theorems.hex_6c.hex_c2.Thm_SumsDifferences_GridClosedForm_Z_le
public import Theorems.hex_bd.hex_f9.Thm_SumsDifferences_GridClosedForm_mono_row
public import Theorems.hex_fa.hex_6d.Thm_SumsDifferences_GridClosedForm_inv_all

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
variable {h : ℕ → ℕ → ℝ} {L S : ℝ}
  (hsym : ∀ i j, h i j = h j i)
  (hcx : ∀ i j, h (i + 2) j + h i j ≤ 2 * h (i + 1) j)
  (hlk : ∀ j, L + h 0 j ≤ h 1 j + h 0 (j + 1))
variable (hs : h 1 1 ≤ S)
  (hstar : 22882 * L ≤ 5820 * S + 8694 * h 1 1 + 23290 * h 0 1 + 1370 * h 0 2)
include hsym hcx hlk hs hstar
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (hmx : ∀ i j, h i j ≤ h (i + 1) j) (hnn : ∀ i j, 0 ≤ h i j) :
    Nin * L ≤ Lam * S := by
  have hE1 := Real.exp_one_gt_d9
  have hk : 0 ≤ kap := by unfold kap; linarith
  have hS : 0 ≤ S := (hnn 1 1).trans hs
  have hLam : 0 ≤ Lam := by unfold Lam; positivity
  -- for every `m`: `(Nin - Z (m+2)) L ≤ Lam S`
  have hm : ∀ m : ℕ, (Nin - Z (m + 2)) * L ≤ Lam * S := by
    intro m
    have hI := inv_all hsym hcx hlk hs hstar m
    have h1 := mono_row hmx (m + 3) (m + 2)
    have h2 := hnn 0 (m + 3)
    have z1 := Z_succ_le (m + 1)
    have z2 := Z_nonneg (m + 2)
    nlinarith [mul_le_mul_of_nonneg_left h1 (Z_nonneg (m + 1)), mul_nonneg z2 h2]
  rcases le_or_gt L 0 with hL | hL
  · have : Nin * L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by unfold Nin; linarith) hL
    linarith [mul_nonneg hLam hS]
  · by_contra hcon
    push_neg at hcon
    obtain ⟨m, hmk⟩ := exists_nat_gt (L / (Nin * L - Lam * S))
    have hpos : 0 < Nin * L - Lam * S := by linarith
    have hz := Z_le (m + 2)
    have hmm := hm m
    push_cast at hz
    rw [div_lt_iff₀ hpos] at hmk
    have : Z (m + 2) * L ≤ L / (m + 3) := by
      rw [show (m:ℝ) + 2 + 1 = m + 3 by ring] at hz
      calc Z (m + 2) * L ≤ 1 / (m + 3) * L := mul_le_mul_of_nonneg_right hz hL.le
        _ = L / (m + 3) := by ring
    have h3 : L / (m + 3) < Nin * L - Lam * S := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
end SumsDifferences.GridClosedForm
