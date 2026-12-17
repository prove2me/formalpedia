-- Prove2me | solution 1 for LossyGBS.eq_S4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:49:04.349801+00:00
-- url     : https://prove2.me/submissions/c69ff408-d2da-43bd-a330-58cb679d537c

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair
open scoped ENNReal Matrix
open MeasureTheory Filter Topology Asymptotics
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

open LossyGBS

/-- The identity (S2) in terms of `a = √A`, `b = √B`. -/
private lemma s2_aux (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a) :
    a ^ 2 / (1 + (a - b) / (a + b)) + b ^ 2 / (1 - (a - b) / (a + b)) + (1 - a ^ 2 - b ^ 2) =
      1 - (a - b) ^ 2 / 2 := by
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · subst hb0
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · subst ha0
      simp
    · have h1 : (a - 0) / (a + 0) = 1 := by
        rw [sub_zero, add_zero, div_self hapos.ne']
      rw [h1]
      norm_num
      ring
  · have hapos : 0 < a := lt_of_lt_of_le hbpos hab
    have hs : 0 < a + b := by linarith
    have e1 : 1 + (a - b) / (a + b) = 2 * a / (a + b) := by
      field_simp
      ring
    have e2 : 1 - (a - b) / (a + b) = 2 * b / (a + b) := by
      field_simp
      ring
    rw [e1, e2]
    field_simp
    ring

theorem solution (r : ℝ) (hr : 0 < r) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    let A := pairA r η
    let B := pairB r η
    let t := (Real.sqrt A - Real.sqrt B) / (Real.sqrt A + Real.sqrt B)
    let u := n0 r * (1 - η)
    A / (1 + t) + B / (1 - t) + (1 - A - B) = 1 - pairDelta r η ∧
    pairDelta r η = η ^ 2 / (2 * pairD r η ^ 3) *
      (Real.sqrt (u ^ 2 + n0 r * (n0 r + 1)) - Real.sqrt 2 * u) ^ 2 ∧
    4 * cr r * η ^ 2 ≤ pairDelta r η := by
  intro A B t u
  have hu : u = n0 r * (1 - η) := rfl
  clear_value u
  have hn0 : 0 < n0 r := by
    unfold n0
    have := Real.sinh_pos_iff.mpr hr
    positivity
  set n := n0 r with hn
  set D := pairD r η with hD
  have hDdef : D = 1 + n * (2 * η - η ^ 2) := rfl
  have hD1 : 1 ≤ D := by
    rw [hDdef]
    have : 0 ≤ n * (2 * η - η ^ 2) := mul_nonneg hn0.le (by nlinarith)
    linarith
  have hDpos : 0 < D := by linarith
  have hDle : D ≤ 1 + n := by
    rw [hDdef]
    have : n * (2 * η - η ^ 2) ≤ n * 1 := mul_le_mul_of_nonneg_left (by nlinarith) hn0.le
    linarith
  have hu0 : 0 ≤ u := by rw [hu]; exact mul_nonneg hn0.le (by linarith)
  have hun : u ≤ n := by
    rw [hu]
    nlinarith
  -- closed forms for A and B
  set W := Real.sqrt (u ^ 2 + n * (n + 1)) with hW
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hWsq : W ^ 2 = u ^ 2 + n * (n + 1) := Real.sq_sqrt (by positivity)
  have hAform : A = η ^ 2 * (u ^ 2 + n * (n + 1)) / D ^ 3 := by
    show (2 * pairBeta r η ^ 2 + pairKappa r η) / pairD r η = _
    unfold pairBeta pairKappa
    rw [← hn, ← hD]
    rw [hu]
    field_simp
    rw [hDdef]
    ring
  have hBform : B = 2 * η ^ 2 * u ^ 2 / D ^ 3 := by
    show 2 * pairBeta r η ^ 2 / pairD r η = _
    unfold pairBeta
    rw [← hn, ← hD]
    rw [hu]
    field_simp
  set s := D * Real.sqrt D with hs
  have hsqrtD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
  have hspos : 0 < s := mul_pos hDpos hsqrtD
  have hs2 : s ^ 2 = D ^ 3 := by
    rw [hs, mul_pow, Real.sq_sqrt hDpos.le]
    ring
  have hsqrtA : Real.sqrt A = η * W / s := by
    rw [hAform]
    rw [show η ^ 2 * (u ^ 2 + n * (n + 1)) / D ^ 3 = (η * W / s) ^ 2 by
      rw [div_pow, mul_pow η W 2, hWsq, hs2]]
    exact Real.sqrt_sq (by positivity)
  have hsqrtB : Real.sqrt B = η * (Real.sqrt 2 * u) / s := by
    rw [hBform]
    rw [show 2 * η ^ 2 * u ^ 2 / D ^ 3 = (η * (Real.sqrt 2 * u) / s) ^ 2 by
      rw [div_pow, mul_pow η (Real.sqrt 2 * u) 2, mul_pow (Real.sqrt 2) u 2,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hs2]
      ring]
    exact Real.sqrt_sq (by positivity)
  -- W ≥ √2 u
  have hWu : Real.sqrt 2 * u ≤ W := by
    rw [hW]
    rw [show Real.sqrt 2 * u = Real.sqrt ((Real.sqrt 2 * u) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  have hDelta : pairDelta r η = (Real.sqrt A - Real.sqrt B) ^ 2 / 2 := rfl
  have hA_sq : A = Real.sqrt A ^ 2 := by
    rw [Real.sq_sqrt]
    rw [hAform]
    positivity
  have hB_sq : B = Real.sqrt B ^ 2 := by
    rw [Real.sq_sqrt]
    rw [hBform]
    positivity
  have hBA : Real.sqrt B ≤ Real.sqrt A := by
    rw [hsqrtA, hsqrtB]
    apply div_le_div_of_nonneg_right _ hspos.le
    exact mul_le_mul_of_nonneg_left hWu hη0
  -- part 2
  have hpart2 : pairDelta r η = η ^ 2 / (2 * D ^ 3) * (W - Real.sqrt 2 * u) ^ 2 := by
    rw [hDelta, hsqrtA, hsqrtB, ← hs2]
    field_simp
  refine ⟨?_, hpart2, ?_⟩
  · -- part 1
    show A / (1 + (Real.sqrt A - Real.sqrt B) / (Real.sqrt A + Real.sqrt B)) +
        B / (1 - (Real.sqrt A - Real.sqrt B) / (Real.sqrt A + Real.sqrt B)) + (1 - A - B) =
        1 - pairDelta r η
    rw [hDelta]
    have key := s2_aux (Real.sqrt A) (Real.sqrt B) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hBA
    rw [← hA_sq, ← hB_sq] at key
    exact key
  · -- part 3
    rw [hpart2]
    have hcr : cr r = (Real.sqrt (2 * n ^ 2 + n) - Real.sqrt 2 * n) ^ 2 / (8 * (1 + n) ^ 3) := rfl
    rw [hcr]
    set Q := Real.sqrt (2 * n ^ 2 + n) with hQ
    have hQsq : Q ^ 2 = 2 * n ^ 2 + n := Real.sq_sqrt (by positivity)
    have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2pos : 0 < Real.sqrt 2 := by positivity
    have hsqrt2ge : (1.4 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1.4 : ℝ) = Real.sqrt (1.4 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    -- Q ≥ √2 n
    have hQn : Real.sqrt 2 * n ≤ Q := by
      rw [hQ, show Real.sqrt 2 * n = Real.sqrt ((Real.sqrt 2 * n) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, hsq2]
      linarith
    -- monotonicity: Q - √2 n ≤ W - √2 u
    have hWu' : u ≤ W := by
      have h1 : u ^ 2 ≤ W ^ 2 := by
        rw [hWsq]
        have : 0 ≤ n * (n + 1) := mul_nonneg hn0.le (by linarith)
        linarith
      exact (pow_le_pow_iff_left₀ hu0 hW0 two_ne_zero).mp h1
    have hbase : Q - Real.sqrt 2 * n ≤ W - Real.sqrt 2 * u := by
      have hR : 0 ≤ W + Real.sqrt 2 * (n - u) := by
        have : 0 ≤ Real.sqrt 2 * (n - u) := mul_nonneg hsqrt2pos.le (by linarith)
        linarith
      have hQle : Q ≤ W + Real.sqrt 2 * (n - u) := by
        rw [hQ, show W + Real.sqrt 2 * (n - u) = Real.sqrt ((W + Real.sqrt 2 * (n - u)) ^ 2) from
          (Real.sqrt_sq hR).symm]
        apply Real.sqrt_le_sqrt
        have expand : (W + Real.sqrt 2 * (n - u)) ^ 2 =
            W ^ 2 + 2 * Real.sqrt 2 * (n - u) * W + Real.sqrt 2 ^ 2 * (n - u) ^ 2 := by ring
        rw [expand, hWsq, hsq2]
        have h1 : 0 ≤ (n - u) := by linarith
        have h2 : 2 * Real.sqrt 2 * (n - u) * W ≥ 2 * 1.4 * (n - u) * u := by
          have h14 : (1.4 : ℝ) * u ≤ Real.sqrt 2 * W :=
            mul_le_mul hsqrt2ge hWu' hu0 hsqrt2pos.le
          have h2nu : 0 ≤ 2 * (n - u) := by linarith
          have := mul_le_mul_of_nonneg_left h14 h2nu
          linarith
        have h3 : 0 ≤ (n - u) * (n - 0.2 * u) := mul_nonneg (by linarith) (by linarith)
        linarith [h2, h3]
      linarith
    have hbase0 : 0 ≤ Q - Real.sqrt 2 * n := by linarith
    have hsqle : (Q - Real.sqrt 2 * n) ^ 2 ≤ (W - Real.sqrt 2 * u) ^ 2 :=
      pow_le_pow_left₀ hbase0 hbase 2
    have hD3 : D ^ 3 ≤ (1 + n) ^ 3 := pow_le_pow_left₀ hDpos.le hDle 3
    have hD3pos : 0 < D ^ 3 := by positivity
    have hn3pos : 0 < (1 + n) ^ 3 := by positivity
    have hX0 : 0 ≤ (Q - Real.sqrt 2 * n) ^ 2 := sq_nonneg _
    calc 4 * ((Q - Real.sqrt 2 * n) ^ 2 / (8 * (1 + n) ^ 3)) * η ^ 2
        = η ^ 2 / 2 * ((Q - Real.sqrt 2 * n) ^ 2 / (1 + n) ^ 3) := by
          field_simp
          ring
      _ ≤ η ^ 2 / 2 * ((Q - Real.sqrt 2 * n) ^ 2 / D ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_left hX0 hD3pos hD3
      _ ≤ η ^ 2 / 2 * ((W - Real.sqrt 2 * u) ^ 2 / D ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hsqle hD3pos.le
      _ = η ^ 2 / (2 * D ^ 3) * (W - Real.sqrt 2 * u) ^ 2 := by
          field_simp
