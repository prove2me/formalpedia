-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.inv_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:39:03.713942+00:00
-- url     : https://prove2.me/submissions/b519d20b-3b23-4efd-b533-dc8df7edba71

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Theorems.hex_bc.hex_67.Thm_SumsDifferences_GridClosedForm_Z_rec
public import Theorems.hex_3a.hex_04.Thm_SumsDifferences_GridClosedForm_Z_succ_le
public import Theorems.hex_32.hex_6a.Thm_SumsDifferences_GridClosedForm_psi_nonneg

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
include hsym hcx hlk
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (m : ℕ)
    (hI : (Nin - Z (m + 2)) * L ≤ Lam * S + (Z (m + 1) - Z (m + 2)) * h 0 (m + 3)
      - Z (m + 1) * h (m + 2) (m + 3)) :
    (Nin - Z (m + 3)) * L ≤ Lam * S + (Z (m + 2) - Z (m + 3)) * h 0 (m + 4)
      - Z (m + 2) * h (m + 3) (m + 4) := by
  have hl := hlk (m + 3)
  have hP := psi_nonneg (f := fun i => h i (m + 3)) (fun k => hcx k (m + 3)) m
  have hw := Z_succ_le (m + 2)
  have hr := Z_rec (m + 1)
  unfold tau at hP
  simp only at hP
  rw [hsym (m + 4) (m + 3)] at hP
  push_cast at hP hr
  rw [← sub_nonneg] at hI ⊢
  have hl' : 0 ≤ h 1 (m + 3) + h 0 (m + 3 + 1) - h 0 (m + 3) - L := by linarith
  have hP' := sub_nonneg.mpr hP
  have key : Lam * S + (Z (m + 2) - Z (m + 3)) * h 0 (m + 4) - Z (m + 2) * h (m + 3) (m + 4)
      - (Nin - Z (m + 3)) * L
      = (Lam * S + (Z (m + 1) - Z (m + 2)) * h 0 (m + 3) - Z (m + 1) * h (m + 2) (m + 3)
          - (Nin - Z (m + 2)) * L)
        + (Z (m + 2) - Z (m + 3)) * (h 1 (m + 3) + h 0 (m + 3 + 1) - h 0 (m + 3) - L)
        + (Z (m + 2) * ((m + 4) * h 1 (m + 3) - (m + 4 - 1) * h 0 (m + 3) - h (m + 3) (m + 4))
          - Z (m + 1) * ((m + 2) * h 1 (m + 3) - (m + 2 - 1) * h 0 (m + 3) - h (m + 2) (m + 3))) := by
    rw [hr]; ring
  rw [key]
  exact add_nonneg (add_nonneg hI (mul_nonneg (by linarith) hl')) hP'
end SumsDifferences.GridClosedForm
