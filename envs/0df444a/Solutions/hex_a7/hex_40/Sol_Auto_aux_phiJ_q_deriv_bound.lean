-- Prove2me | solution 1 for Auto.aux_phiJ_q_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:28:50.209536+00:00
-- url     : https://prove2.me/submissions/66170e46-388a-47a0-bb05-3e8be71a08e9

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_a1.hex_bf.Thm_Auto_aux_phiJ_inner_sqrt_deriv_bound
public import Theorems.hex_cb.hex_8e.Thm_Auto_aux_phiJ_q_iteratedDeriv_eq_inner
public import Theorems.hex_ce.hex_b7.Thm_Auto_aux_phiJ_q_iteratedDeriv_eq_outer

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (A B : Set ℝ) (theta p : ℝ → ℝ) (C : ℝ)
    (hAclosed : IsClosed A) (hAB : A ⊆ interior B)
    (htheta_one : ∀ x ∈ B, theta x = 1)
    (htheta_nonneg : ∀ x, 0 ≤ theta x)
    (hp_off : ∀ x ∉ A, p x = 0)
    (hp : ContDiff ℝ (⊤ : ℕ∞) p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_le_one : ∀ x, p x ≤ 1)
    (htheta_deriv : ∀ m : ℕ, m < 3 → ∀ x,
      |iteratedDeriv m theta x| ≤ (2 : ℝ) ^ (5 * m + 1) * C)
    (hp_deriv : ∀ m : ℕ, m < 3 → ∀ x, |iteratedDeriv m p x| ≤ 1)
    (hC : 1 ≤ C) (m : ℕ) (hm : m < 3) (x : ℝ) :
    |iteratedDeriv m (aux_phiJ_q theta p) x| ≤ (2 : ℝ) ^ 12 * C := by
  have hsqrt : √2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hcoeff : 2 * ((2 : ℝ) ^ (5 * m + 1) * C) ≤ (2 : ℝ) ^ 12 * C := by
    interval_cases m <;> norm_num <;> nlinarith [hC]
  by_cases hx : x ∈ A
  · rw [aux_phiJ_q_iteratedDeriv_eq_inner A B theta p hAB htheta_one hx m]
    calc
      |iteratedDeriv m (fun y => √(2 - p y)) x| ≤ 2 :=
        aux_phiJ_inner_sqrt_deriv_bound p hp hp_nonneg hp_le_one hp_deriv m hm x
      _ ≤ (2 : ℝ) ^ 12 * C := by nlinarith [hC]
  · rw [aux_phiJ_q_iteratedDeriv_eq_outer A theta p hAclosed htheta_nonneg hp_off hx m,
      iteratedDeriv_const_mul_field]
    calc
      |√2 * iteratedDeriv m theta x| = √2 * |iteratedDeriv m theta x| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 2 * ((2 : ℝ) ^ (5 * m + 1) * C) := by
        exact mul_le_mul hsqrt (htheta_deriv m hm x) (abs_nonneg _) (by norm_num)
      _ ≤ (2 : ℝ) ^ 12 * C := hcoeff
end Auto
