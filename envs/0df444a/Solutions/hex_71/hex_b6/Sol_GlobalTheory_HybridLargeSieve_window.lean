-- Prove2me | solution 1 for GlobalTheory.HybridLargeSieve.window
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:26:23.540798+00:00
-- url     : https://prove2.me/submissions/7ba96903-a16b-417b-a202-8ad50a715a5d

import Mathlib
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralNormSqLp
import Definitions.hex_23.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultiplicativeLargeSieveStatement
import Definitions.hex_35.hex_55.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HybridLargeSieve
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_bf.hex_d9.Thm_GlobalTheory_T_sum_norm_sq_primitive_char_sum_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open GlobalTheory GlobalTheory.HybridLargeSieve
namespace GlobalTheory.HybridLargeSieve
theorem _root_.solution (Q N : ℕ) (a : ℕ → ℂ) (T x : ℝ) (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hx : 0 < x) :
    ∑ q ∈ Finset.range Q, ∑ᶠ χ ∈ {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive},
      ‖∑ n ∈ (Finset.Icc 1 N).filter
        (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x * Real.exp (1 / T)), a n * χ (n : ZMod (q + 1))‖ ^ 2 ≤
    ∑ n ∈ (Finset.Icc 1 N).filter
        (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x * Real.exp (1 / T)),
      ((Q : ℝ) ^ 2 + 8 * (2 * n / T + 1)) * ‖a n‖ ^ 2 := by
  set S := (Finset.Icc 1 N).filter (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x * Real.exp (1 / T)) with hS
  have hT0 : 0 < T := by linarith
  have hu0 : 0 ≤ 1 / T := by positivity
  have hu1 : 1 / T ≤ 1 := by rw [div_le_one hT0]; exact hT
  have hxy : x ≤ x * Real.exp (1 / T) := le_mul_of_one_le_right hx.le (Real.one_le_exp hu0)
  have hML : ⌊x⌋₊ + (⌊x * Real.exp (1 / T)⌋₊ - ⌊x⌋₊) = ⌊x * Real.exp (1 / T)⌋₊ :=
    Nat.add_sub_cancel' (Nat.floor_mono hxy)
  have hsub : S ⊆ Finset.Ioc ⌊x⌋₊ (⌊x⌋₊ + (⌊x * Real.exp (1 / T)⌋₊ - ⌊x⌋₊)) := by
    intro n hn
    have hn' := (Finset.mem_filter.1 hn).2
    rw [Finset.mem_Ioc, hML]
    exact ⟨(Nat.floor_lt hx.le).2 hn'.1, Nat.le_floor hn'.2⟩
  have hL : ((⌊x * Real.exp (1 / T)⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) ≤ 2 * x / T + 1 := by
    rw [Nat.cast_sub (Nat.floor_mono hxy)]
    have h1 := Nat.floor_le (hx.le.trans hxy)
    have h2 := Nat.sub_one_lt_floor x
    have h3 : Real.exp (1 / T) - 1 ≤ 2 * (1 / T) := by
      have := Real.abs_exp_sub_one_le (x := 1 / T) (by rw [abs_of_nonneg hu0]; exact hu1)
      rw [abs_of_nonneg hu0] at this
      exact (le_abs_self _).trans this
    have h4 : x * (Real.exp (1 / T) - 1) ≤ x * (2 * (1 / T)) := mul_le_mul_of_nonneg_left h3 hx.le
    have h5 : x * (2 * (1 / T)) = 2 * x / T := by ring
    nlinarith
  let b : ℕ → ℂ := fun n => if n ∈ S then a n else 0
  have key := GlobalTheory.T.sum_norm_sq_primitive_char_sum_le Q ⌊x⌋₊ (⌊x * Real.exp (1 / T)⌋₊ - ⌊x⌋₊) b hQ
  have hinner : ∀ (q : ℕ) (χ : DirichletCharacter ℂ (q + 1)),
      ∑ n ∈ S, a n * χ (n : ZMod (q + 1)) =
        ∑ n ∈ Finset.Ioc ⌊x⌋₊ (⌊x⌋₊ + (⌊x * Real.exp (1 / T)⌋₊ - ⌊x⌋₊)), b n * χ (n : ZMod (q + 1)) := by
    intro q χ
    calc ∑ n ∈ S, a n * χ (n : ZMod (q + 1)) = ∑ n ∈ S, b n * χ (n : ZMod (q + 1)) :=
          Finset.sum_congr rfl (fun n hn => by simp [b, hn])
      _ = _ := Finset.sum_subset hsub (fun n _ hn => by simp [b, hn])
  have hR : ∑ n ∈ Finset.Ioc ⌊x⌋₊ (⌊x⌋₊ + (⌊x * Real.exp (1 / T)⌋₊ - ⌊x⌋₊)), ‖b n‖ ^ 2 =
      ∑ n ∈ S, ‖a n‖ ^ 2 := by
    rw [← Finset.sum_subset hsub (fun n _ hn => by simp [b, hn])]
    exact Finset.sum_congr rfl (fun n hn => by simp [b, hn])
  simp only [hinner]
  refine key.trans ?_
  rw [hR, Finset.mul_sum]
  refine Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hxn : x < n := (Finset.mem_filter.1 hn).2.1
  have h2 : 2 * x / T + 1 ≤ 2 * n / T + 1 := by gcongr
  have h3 : 0 ≤ 2 * (n : ℝ) / T + 1 := by positivity
  have h4 := Real.pi_le_four
  have h5 := Real.pi_pos
  have h6 : ((⌊x * Real.exp (1 / T)⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) ≤ 2 * n / T + 1 := hL.trans h2
  nlinarith
end GlobalTheory.HybridLargeSieve
