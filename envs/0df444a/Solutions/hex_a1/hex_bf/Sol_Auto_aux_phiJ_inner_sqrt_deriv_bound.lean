-- Prove2me | solution 1 for Auto.aux_phiJ_inner_sqrt_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:26:21.197074+00:00
-- url     : https://prove2.me/submissions/9d1346ef-8fe9-4ee2-9575-b77ddc979cf1

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_5d.hex_ae.Thm_Auto_aux_phiJ_sqrt_comp_second_deriv_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (p : ℝ → ℝ) (hp : ContDiff ℝ (⊤ : ℕ∞) p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_le_one : ∀ x, p x ≤ 1)
    (hp_deriv : ∀ m : ℕ, m < 3 → ∀ x, |iteratedDeriv m p x| ≤ 1)
    (m : ℕ) (hm : m < 3) (x : ℝ) :
    |iteratedDeriv m (fun y => √(2 - p y)) x| ≤ 2 := by
  have hf : ContDiff ℝ 2 (fun y : ℝ => 2 - p y) :=
    (contDiff_const.sub hp).of_le (WithTop.coe_le_coe.mpr le_top)
  have hf0 : ∀ y, 1 ≤ 2 - p y := by
    intro y
    linarith [hp_le_one y]
  have hf1 : ∀ y, |deriv (fun z : ℝ => 2 - p z) y| ≤ 1 := by
    intro y
    rw [deriv_const_sub]
    simpa [iteratedDeriv_one, abs_neg] using hp_deriv 1 (by omega) y
  have hf2 : ∀ y, |iteratedDeriv 2 (fun z : ℝ => 2 - p z) y| ≤ 1 := by
    intro y
    rw [iteratedDeriv_const_sub (by norm_num) (2 : ℝ), iteratedDeriv_neg, abs_neg]
    exact hp_deriv 2 (by omega) y
  interval_cases m
  · rw [iteratedDeriv_zero]
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      √(2 - p x) ≤ √2 := Real.sqrt_le_sqrt (by linarith [hp_nonneg x])
      _ ≤ 2 := by
        rw [Real.sqrt_le_iff]
        norm_num
  · have hfx : 0 < 2 - p x := by linarith [hp_le_one x]
    have hsqrt : 1 ≤ √(2 - p x) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (hf0 x)
    have hp' : HasDerivAt p (deriv p x) x :=
      (hp.contDiffAt.differentiableAt (by simp)).hasDerivAt
    have hcomp := (Real.hasDerivAt_sqrt hfx.ne').comp x (hp'.const_sub (2 : ℝ))
    rw [iteratedDeriv_one]
    change |deriv ((fun y : ℝ => √y) ∘ fun y : ℝ => 2 - p y) x| ≤ 2
    rw [hcomp.deriv]
    calc
      |(1 / (2 * √(2 - p x))) * -deriv p x| =
          (1 / (2 * √(2 - p x))) * |deriv p x| := by
            rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
      _ ≤ (1 / (2 * √(2 - p x))) * 1 := by
        gcongr
        simpa [iteratedDeriv_one] using hp_deriv 1 (by omega) x
      _ ≤ 1 / 2 := by
        have hden : 0 < 2 * √(2 - p x) := by positivity
        have hdenle : 2 ≤ 2 * √(2 - p x) := by nlinarith [hsqrt]
        have hinv : (2 * √(2 - p x))⁻¹ ≤ (2 : ℝ)⁻¹ :=
          (inv_le_inv₀ hden (by norm_num)).mpr hdenle
        convert hinv using 1 <;> ring
      _ ≤ 2 := by norm_num
  · exact (aux_phiJ_sqrt_comp_second_deriv_bound hf hf0 hf1 hf2 x).trans (by norm_num)
end Auto
