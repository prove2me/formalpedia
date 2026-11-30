-- Prove2me | solution 1 for GlobalTheory.SizeLeafCheck.tree_leaf_parameter_arithmetic_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:17:03.938071+00:00
-- url     : https://prove2.me/submissions/872945f3-3803-41b1-a6d3-818cac63f1ee

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_54.hex_8a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_TreeLeafParameterArithmeticOfBounds
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Formalism.L2.Indef Formalism.L2.Indef.Tree NumberField
noncomputable section
open GlobalTheory GlobalTheory.SizeLeafCheck
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
set_option maxHeartbeats 800000
namespace GlobalTheory.SizeLeafCheck
theorem _root_.solution (O : FunData K Df) (C b : ℝ) (hC : 1 ≤ C) (h1 : leafHypothesesConst O) (h7 : LatticeConstantBound O b)
    (hb : (O.m : ℝ) * O.f * (O.N : ℝ) ^ 2 ≤ b) (hN : 80 * O.r ^ 4 ≤ O.N)
    (hL : 2 * Real.log (2 * C) ≤ Real.log b) : DegreeAndSizeBounds O C b := by
  obtain ⟨hm2n, hmkn, hm4fn, hfkn⟩ := h1
  have hm2 : (2 : ℝ) ≤ O.m := by exact_mod_cast hm2n
  have hm4f : (O.m : ℝ) ^ 4 ≤ O.f := by exact_mod_cast hm4fn
  have hfk : (O.f : ℝ) ≤ O.k := by exact_mod_cast hfkn
  have hf16 : (16 : ℝ) ≤ O.f := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hm2 4]
  have hr : O.r = (O.k : ℝ) + O.m - 1 := rfl
  have hnr : (O.nr : ℝ) = O.r + 1 := by unfold FunData.nr; push_cast; linarith
  have hs : (O.s : ℝ) = O.r + 6 := by unfold FunData.s; push_cast; linarith
  have hr17 : 17 ≤ O.r := by linarith
  have hmr : (O.m : ℝ) ≤ O.r := by linarith
  set r := O.r
  set N : ℝ := (O.N : ℝ)
  set m : ℝ := (O.m : ℝ)
  have hnp : O.np ≤ 2 * m * r := by unfold FunData.np; nlinarith
  have hnp1 : 1 ≤ O.np := by unfold FunData.np; nlinarith
  have hn4 : (r + 1) ^ 4 ≤ N := by
    have : (r + 1) ^ 4 ≤ (2 * r) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    nlinarith [pow_nonneg (by linarith : 0 ≤ r) 4]
  have hn1 : 1 ≤ r + 1 := by linarith
  have hn3 : (r + 1) ^ 3 ≤ N := (pow_le_pow_right₀ hn1 (by norm_num)).trans hn4
  have hnN : r + 1 ≤ N := by
    have := (pow_le_pow_right₀ hn1 (by norm_num : 1 ≤ 4)).trans hn4
    simpa using this
  have hN1 : 18 ≤ N := by linarith
  have hN3 : N ≤ N ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hN23 : 18 * N ^ 2 ≤ N ^ 3 := by
    have := mul_le_mul_of_nonneg_right hN1 (sq_nonneg N)
    linarith
  have hn7 : (r + 1) ^ 7 ≤ N ^ 3 := by
    have : (r + 1) ^ 7 = (r + 1) ^ 4 * (r + 1) ^ 3 := by ring
    rw [this]
    have := mul_le_mul hn4 hn3 (by positivity) (by linarith)
    linarith [sq_nonneg N]
  have hmN2 : m * N ^ 2 * 16 ≤ b := by
    have : m * N ^ 2 * 16 ≤ m * N ^ 2 * O.f := mul_le_mul_of_nonneg_left hf16 (by positivity)
    linarith
  have hN2b : 32 * N ^ 2 ≤ b := by
    have := mul_le_mul_of_nonneg_right hm2 (sq_nonneg N)
    linarith
  have hb1 : 10000 ≤ b := by
    have := mul_le_mul hN1 hN1 (by norm_num) (by linarith)
    linarith
  set u := Real.sqrt b with hu
  have hu2 : u * u = b := Real.mul_self_sqrt (by linarith)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu100 : 100 ≤ u := Real.le_sqrt_of_sq_le (by linarith)
  have hNu : N ≤ u := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg N])
  have hsl : Real.sqrt (O.Lc : ℝ) ≤ u := Real.sqrt_le_sqrt h7
  have hsm : Real.sqrt m ≤ r + 1 := Real.sqrt_le_iff.mpr ⟨by linarith,
    le_trans (by linarith) (le_self_pow₀ hn1 two_ne_zero)⟩
  have hP : 0 ≤ C * N ^ 3 := by positivity
  have hP1 : N ^ 3 ≤ C * N ^ 3 := le_mul_of_one_le_left (by positivity) hC
  have hPu : 100 * (C * N ^ 3) ≤ C * N ^ 3 * u := by
    have := mul_le_mul_of_nonneg_left hu100 hP
    linarith
  have hga : (O.ga C : ℝ) + 1 ≤ 2 * (C * N ^ 3 * u) := by
    have a1 : (⌈C * N ^ 3 + C * (O.nr : ℝ) ^ 7 + C * (O.nr : ℝ) ^ 3 * Real.sqrt (O.Lc : ℝ)⌉₊ : ℝ) + 1 ≤
        2 * (C * N ^ 3 * u) := by
      have := Nat.ceil_lt_add_one (a := C * N ^ 3 + C * (O.nr : ℝ) ^ 7 + C * (O.nr : ℝ) ^ 3 * Real.sqrt (O.Lc : ℝ))
        (by positivity)
      rw [hnr] at this ⊢
      have e1 : C * (r + 1) ^ 7 ≤ C * N ^ 3 := mul_le_mul_of_nonneg_left hn7 (by linarith)
      have e2 : C * (r + 1) ^ 3 * Real.sqrt (O.Lc : ℝ) ≤ C * N ^ 3 * u :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hn3.trans hN3) (by linarith)) hsl (Real.sqrt_nonneg _) hP
      linarith
    have a2 : ((2 * O.N ^ 3 + 2 * O.s + 3 : ℕ) : ℝ) + 1 ≤ 2 * (C * N ^ 3 * u) := by
      push_cast; rw [hs]; linarith
    have a3 : (⌈48 * (O.nr : ℝ) ^ 2 * Real.sqrt m⌉₊ : ℝ) + 1 ≤ 2 * (C * N ^ 3 * u) := by
      have := Nat.ceil_lt_add_one (a := 48 * (O.nr : ℝ) ^ 2 * Real.sqrt m) (by positivity)
      rw [hnr] at this ⊢
      have e1 : 48 * (r + 1) ^ 2 * Real.sqrt m ≤ 48 * (r + 1) ^ 2 * (r + 1) :=
        mul_le_mul_of_nonneg_left hsm (by positivity)
      have e2 : 48 * (r + 1) ^ 2 * (r + 1) = 48 * (r + 1) ^ 3 := by ring
      linarith
    unfold FunData.ga
    rw [Nat.cast_max, Nat.cast_max]
    rcases max_choice (max (⌈C * N ^ 3 + C * (O.nr : ℝ) ^ 7 + C * (O.nr : ℝ) ^ 3 * Real.sqrt (O.Lc : ℝ)⌉₊ : ℝ)
      ((2 * O.N ^ 3 + 2 * O.s + 3 : ℕ) : ℝ)) (⌈48 * (O.nr : ℝ) ^ 2 * Real.sqrt m⌉₊ : ℝ) with h | h
    · rw [h]
      rcases max_choice (⌈C * N ^ 3 + C * (O.nr : ℝ) ^ 7 + C * (O.nr : ℝ) ^ 3 * Real.sqrt (O.Lc : ℝ)⌉₊ : ℝ)
        ((2 * O.N ^ 3 + 2 * O.s + 3 : ℕ) : ℝ) with h' | h' <;> rw [h'] <;> assumption
    · rw [h]; exact a3
  have hnpb : O.np ≤ b := by
    have : 2 * m * r ≤ 2 * m * N := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have : 2 * m * N ≤ m * N ^ 2 * 16 := by
      have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 16 * N by linarith)
        (mul_nonneg (by linarith : (0:ℝ) ≤ m) (by linarith : (0:ℝ) ≤ N))
      linarith
    linarith
  have hRp : O.Rp C ≤ C * m * N ^ 3 * b := by
    unfold FunData.Rp
    have e1 : (m + 1) * ((O.ga C : ℝ) + 1) ≤ (2 * m) * (2 * (C * N ^ 3 * u)) :=
      mul_le_mul (by linarith) hga (by positivity) (by linarith)
    have hQ : 0 ≤ m * (C * N ^ 3) * u := by positivity
    have e2 : 100 * (m * (C * N ^ 3) * u) ≤ C * m * N ^ 3 * b := by
      have t1 := mul_le_mul_of_nonneg_left hu100 hQ
      have t2 : m * (C * N ^ 3) * u * u = C * m * N ^ 3 * b := by
        calc _ = C * m * N ^ 3 * (u * u) := by ring
          _ = _ := by rw [hu2]
      linarith
    have e3 : 4 * b ≤ C * m * N ^ 3 * b := by
      have t1 : 4 ≤ C * m * N ^ 3 := by
        have := mul_le_mul hm2 (show (2 : ℝ) ≤ C * N ^ 3 by linarith) (by norm_num) (by linarith)
        linarith
      exact mul_le_mul_of_nonneg_right t1 (by linarith)
    have h7' : (O.Lc : ℝ) ≤ b := h7
    linarith
  refine ⟨hb, hN, hnp, hRp, ?_⟩
  have hRp0 : 0 < O.Rp C := by
    unfold FunData.Rp
    have : (0 : ℝ) ≤ (m + 1) * ((O.ga C : ℝ) + 1) + O.Lc := by positivity
    linarith
  have e4 : C * m * N ^ 3 * b ≤ C * u ^ 5 := by
    have : m * N ^ 3 ≤ b * u := by
      have : m * N ^ 3 = (m * N ^ 2) * N := by ring
      rw [this]
      exact mul_le_mul (by linarith [mul_nonneg (by linarith : (0:ℝ) ≤ m) (sq_nonneg N)]) hNu (by linarith) (by linarith)
    have h5 : u ^ 5 = b * u * b := by
      calc _ = (u * u) * u * (u * u) := by ring
        _ = _ := by rw [hu2]
    rw [h5, mul_assoc C, mul_assoc C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by linarith)) (by linarith)
  have e5 : O.np * O.Rp C ≤ (2 * C) * u ^ 7 := by
    have := mul_le_mul hnpb (hRp.trans e4) hRp0.le (by linarith)
    have h7 : b * (C * u ^ 5) = C * u ^ 7 := by
      calc _ = (u * u) * (C * u ^ 5) := by rw [hu2]
        _ = _ := by ring
    have : 0 ≤ C * u ^ 7 := by positivity
    linarith
  have e6 := Real.log_le_log (by positivity) e5
  rw [Real.log_mul (x := 2 * C) (by positivity) (by positivity), Real.log_pow, hu, Real.log_sqrt (by linarith)] at e6
  push_cast at e6
  linarith
end GlobalTheory.SizeLeafCheck
