-- Prove2me | solution 1 for Auto.aux_C_gaussianBumpEstimate_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:03:58.097552+00:00
-- url     : https://prove2.me/submissions/1d37114f-dc03-4a88-aba6-5095473fa339

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9e.hex_7e.Thm_Auto_aux_nat_le_two_pow
public import Theorems.hex_94.hex_6d.Thm_Auto_aux_gaussianEstimate_coeff_nonneg
public import Theorems.hex_09.hex_a3.Thm_Auto_aux_C_gaussianEstimate_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) :
    C_gaussianBumpEstimate N ≤ (2 : ℝ) ^ (8 * (N + 1) ^ 2) := by
  let B : ℝ := (2 : ℝ) ^ (7 * (N + 1) ^ 2)
  have hBnonneg : 0 ≤ B := by dsimp [B]; positivity
  have hC (l : ℕ) (hl : l ≤ N) : C_gaussianEstimate l ≤ B := by
    dsimp [B]
    calc
      C_gaussianEstimate l ≤ (2 : ℝ) ^ (7 * (l + 1) ^ 2) :=
        aux_C_gaussianEstimate_bound l
      _ ≤ (2 : ℝ) ^ (7 * (N + 1) ^ 2) := by
        apply pow_le_pow_right₀ (by norm_num)
        exact Nat.mul_le_mul_left 7
          (Nat.pow_le_pow_left (Nat.succ_le_succ hl) 2)
  have hCnonneg (l : ℕ) : 0 ≤ C_gaussianEstimate l := by
    unfold C_gaussianEstimate
    apply mul_nonneg (Real.exp_pos _).le
    apply Finset.sum_nonneg
    intro k _
    exact aux_gaussianEstimate_coeff_nonneg l k
  have hterm (l : ℕ) (hl : l ∈ Finset.range (N + 1)) :
      (N.choose l : ℝ) * C_gaussianEstimate l ≤ (2 : ℝ) ^ N * B := by
    have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hchoose : (N.choose l : ℝ) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast (Nat.choose_le_two_pow N l)
    exact mul_le_mul hchoose (hC l hlN) (hCnonneg l) (by positivity)
  have hsum : ∑ l ∈ Finset.range (N + 1),
      (N.choose l : ℝ) * C_gaussianEstimate l ≤
      ((N + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ N * B) := by
    simpa [Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul (Finset.range (N + 1))
        (fun l => (N.choose l : ℝ) * C_gaussianEstimate l)
        ((2 : ℝ) ^ N * B) (by
          intro l hl
          exact hterm l hl))
  have hsumNonneg : 0 ≤ ∑ l ∈ Finset.range (N + 1),
      (N.choose l : ℝ) * C_gaussianEstimate l := by
    apply Finset.sum_nonneg
    intro l _
    exact mul_nonneg (by positivity) (hCnonneg l)
  have hrpow : Real.rpow (2 * Real.pi) (-(N : ℝ)) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · nlinarith [Real.pi_gt_three]
    · linarith
  have hcard : ((N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
    norm_cast
    exact (aux_nat_le_two_pow (N + 1))
  unfold C_gaussianBumpEstimate
  calc
    Real.rpow (2 * Real.pi) (-(N : ℝ)) *
        ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * C_gaussianEstimate l ≤
      ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * C_gaussianEstimate l := by
        simpa using mul_le_mul_of_nonneg_right hrpow hsumNonneg
    _ ≤ ((N + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ N * B) := hsum
    _ ≤ (2 : ℝ) ^ (N + 1) * ((2 : ℝ) ^ N * B) := by gcongr
    _ = (2 : ℝ) ^ (7 * (N + 1) ^ 2 + 2 * N + 1) := by
      dsimp [B]
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ (2 : ℝ) ^ (8 * (N + 1) ^ 2) := by
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith
end Auto
