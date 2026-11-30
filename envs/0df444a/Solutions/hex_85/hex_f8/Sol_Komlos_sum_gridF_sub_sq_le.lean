-- Prove2me | solution 1 for Komlos.sum_gridF_sub_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:55:02.272066+00:00
-- url     : https://prove2.me/submissions/d49f7238-3b42-4e11-8e8f-b9d19aea3d3d

module
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Theorems.hex_7d.hex_ac.Thm_Komlos_cast_gridM
public import Theorems.hex_12.hex_9c.Thm_Komlos_gridZ_eq
public import Theorems.hex_1a.hex_b1.Thm_Komlos_gridZ_pos
public import Theorems.hex_06.hex_e5.Thm_Komlos_sum_tent_sub_sq_le


set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution {N : ℕ} (hN : 0 < N) (m : ℤ) (K : Finset ℤ) :
    ∑ j ∈ K, (gridF N j - gridF N (j - m)) ^ 2 ≤ (m : ℝ) ^ 2 / (12 * (N : ℝ) ^ 2) := by
  have htent := sum_tent_sub_sq_le (gridM N) m K
  rw [cast_gridM] at htent
  simp_rw [gridF, div_sub_div_same, div_pow, Real.sq_sqrt (gridZ_pos hN).le]
  rw [← sum_div, div_le_div_iff₀ (gridZ_pos hN) (by positivity), gridZ_eq]
  nlinarith [mul_le_mul_of_nonneg_right htent (by positivity : (0 : ℝ) ≤ 12 * (N : ℝ) ^ 2),
    sq_nonneg (m : ℝ), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
end Komlos
