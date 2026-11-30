-- Prove2me | solution 1 for Komlos.shiftDist_cubeP_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:11:25.865072+00:00
-- url     : https://prove2.me/submissions/afb38a42-8af2-401b-908d-64732d9fd04a

module
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
public import Theorems.hex_66.hex_62.Thm_Komlos_cubeP_apply
public import Theorems.hex_3f.hex_d9.Thm_Komlos_support_cubeP_subset
public import Theorems.hex_6a.hex_f4.Thm_Komlos_sum_cubeF_sub_mul_cubeF_sub
public import Theorems.hex_89.hex_2a.Thm_Komlos_sum_cubeF_sub_sq
public import Theorems.hex_5d.hex_ff.Thm_Komlos_support_gridF_subset_shiftBox
public import Theorems.hex_e1.hex_a6.Thm_Komlos_support_gridF_sub_subset_shiftBox
public import Theorems.hex_72.hex_d5.Thm_Komlos_gridF_nonneg
public import Theorems.hex_4c.hex_2b.Thm_Komlos_one_sub_sum_le_prod
public import Theorems.hex_e4.hex_b0.Thm_Komlos_sum_gridF_sq
public import Theorems.hex_4e.hex_0c.Thm_Komlos_sum_gridF_sub_sq
public import Theorems.hex_85.hex_f8.Thm_Komlos_sum_gridF_sub_sq_le
public import Theorems.hex_e1.hex_35.Thm_Komlos_sum_sub_sq_eq
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
public import Theorems.hex_fc.hex_ba.Thm_Komlos_tvDist_sq_le
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero
attribute [local simp] Komlos.tr_zero


attribute [local simp] Komlos.cubeP_apply

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp
namespace Komlos
theorem _root_.solution {d N : ℕ} (hN : 0 < N) (h : Fin d → ℤ) :
    shiftDist (cubeP d N) h ^ 2 ≤ (∑ k, ((h k : ℝ) / N) ^ 2) / 12 := by
  set K := shiftBox N h
  set A : Fin d → ℝ := fun k ↦ ∑ j ∈ K, gridF N j * gridF N (j - h k)
  have hp : ∑ g ∈ Fintype.piFinset (fun _ ↦ K), cubeF d N (g - 0) ^ 2 = 1 := by
    refine sum_cubeF_sub_sq hN 0 ?_
    intro k
    simpa only [Pi.zero_apply, sub_zero] using support_gridF_subset_shiftBox N h
  have hq := sum_cubeF_sub_sq hN h (support_gridF_sub_subset_shiftBox N h)
  refine (tvDist_sq_le (support_cubeP_subset (support_gridF_subset_shiftBox N h))
    ?_ ?_ ?_ hp hq).trans ?_
  · intro g hg
    refine support_cubeF_sub_subset (support_gridF_sub_subset_shiftBox N h)
      (ne_zero_pow two_ne_zero ?_)
    simpa only [Finsupp.mem_support_iff, tr_apply, cubeP_apply] using hg
  · intro g _
    simp only [sub_zero, cubeP_apply]
  · intro g _
    rw [tr_apply, cubeP_apply]
  · rw [sum_sub_sq_eq hp hq, sum_cubeF_sub_mul_cubeF_sub]
    simp only [Pi.zero_apply, sub_zero]
    refine le_trans (b := ∑ k, 2 * (1 - A k)) ?_ ?_
    · suffices 1 - ∏ k, A k ≤ ∑ k, (1 - A k) by
        simpa only [Finset.mul_sum, mul_sub, mul_one] using
          mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 2)
      rw [sub_le_comm]
      refine (one_sub_sum_le_prod univ (fun k ↦ 1 - A k) ?_ ?_).trans_eq ?_
      · intro k _
        apply sub_nonneg.mpr
        apply (Real.sum_mul_le_sqrt_mul_sqrt K (gridF N) (fun j ↦ gridF N (j - h k))).trans
        rw [sum_gridF_sq hN (support_gridF_subset_shiftBox N h),
          sum_gridF_sub_sq hN (h k) (support_gridF_sub_subset_shiftBox N h k),
          Real.sqrt_one, mul_one]
      · intro k _
        refine sub_le_self _ (sum_nonneg ?_)
        intro j _
        exact mul_nonneg (gridF_nonneg N j) (gridF_nonneg N (j - h k))
      · simp only [sub_sub_cancel]
    · rw [sum_div]
      refine sum_le_sum ?_
      intro k _
      rw [mul_sub, mul_one, ← sum_sub_sq_eq
        (sum_gridF_sq hN (support_gridF_subset_shiftBox N h))
        (sum_gridF_sub_sq hN (h k) (support_gridF_sub_subset_shiftBox N h k))]
      simpa only [div_pow, div_div, mul_comm (12 : ℝ)] using sum_gridF_sub_sq_le hN (h k) K
end Komlos
