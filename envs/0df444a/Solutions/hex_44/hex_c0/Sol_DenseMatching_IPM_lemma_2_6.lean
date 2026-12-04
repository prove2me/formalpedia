-- Prove2me | solution 1 for DenseMatching.IPM.lemma_2_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:46:34.598884+00:00
-- url     : https://prove2.me/submissions/3f38a338-8c6e-497d-8bda-c57de550a3ed

import Mathlib
import Definitions.hex_ca.hex_91.Def_DenseMatching_IPM_Tools

/-!
Informal proof. Let `p = 1 - δ`, `δ = e^{-ϱ}`, `a = 1/p - 1 = δ/p ≤ 1/ϱ`. Then
`M := E e^{xζ} = p e^{xa} + δ e^{-x}` and `ln M ≤ M - 1`. With `pa = δ` the linear terms cancel.
Case `|x| ≤ 1`: Taylor with cubic remainder (`|e^y - 1 - y - y²/2| ≤ 2|y|³/9` for `|y| ≤ 1`)
gives `M - 1 ≤ x²a/2 + (2/9)|x|³δ(a² + 1)`; use `|x|a ≤ 10⁻³`, `|x|δ ≤ (ϱ/10³)(2/ϱ²)`.
Case `|x| > 1` (so `ϱ ≥ 10³`): bound `p e^{xa}` the same way and `δ(e^{-x} - 1 + x) ≤ 2δe^{|x|}`,
which is at most `0.005 x²/ϱ` because `400ϱ e^{|x|} ≤ e^ϱ`.
-/

open MeasureTheory

lemma dm26_exp_cubic {y : ℝ} (hy : |y| ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + 2 / 9 * |y| ^ 3 := by
  have h := Real.exp_bound hy (n := 3) (by norm_num)
  have h' := (abs_le.mp h).2
  simp [Finset.sum_range_succ, Nat.factorial] at h'
  norm_num at h'
  linarith

lemma dm26_integral (ϱ x : ℝ) (hϱ : 0 < ϱ) :
    ∫ y, Real.exp (x * y) ∂(DenseMatching.IPM.retentionLaw ϱ) =
      (1 - Real.exp (-ϱ)) * Real.exp (x * (1 / (1 - Real.exp (-ϱ)) - 1)) +
        Real.exp (-ϱ) * Real.exp (x * (-1)) := by
  have hp0 : 0 ≤ 1 - Real.exp (-ϱ) := by
    have : Real.exp (-ϱ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  unfold DenseMatching.IPM.retentionLaw DenseMatching.IPM.retentionProb
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (by simp; positivity)]
  · simp
  · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem solution (ϱ : ℝ) (hϱ : 0 < ϱ) (x : ℝ) (hx : |x| ≤ 1 / 10 ^ 3 * ϱ) :
    Real.log (∫ y, Real.exp (x * y) ∂(DenseMatching.IPM.retentionLaw ϱ)) ≤ 0.51 * x ^ 2 / ϱ := by
  rw [dm26_integral ϱ x hϱ]
  set δ := Real.exp (-ϱ) with hδdef
  set p := 1 - δ with hpdef
  set a := 1 / p - 1 with hadef
  set t := |x| with htdef
  have hE : Real.exp ϱ * δ = 1 := by rw [hδdef, ← Real.exp_add]; simp
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp0 : 0 < p := by rw [hpdef]; linarith
  have hap : a * p = δ := by rw [hadef]; field_simp; ring
  have haeq : a = δ / p := by rw [← hap]; field_simp
  have ha0 : 0 < a := by rw [haeq]; positivity
  have hE1 : 1 + ϱ ≤ Real.exp ϱ := by linarith [Real.add_one_le_exp ϱ]
  have hE2 : 1 + ϱ + ϱ ^ 2 / 2 ≤ Real.exp ϱ := Real.quadratic_le_exp_of_nonneg hϱ.le
  have haϱ : a * ϱ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hE1 hδ0.le
    rw [haeq, div_mul_eq_mul_div, div_le_one hp0, hpdef]
    linear_combination h + hE
  have hδϱ : δ * ϱ ^ 2 ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left hE2 hδ0.le
    have : 0 ≤ δ * (1 + ϱ) := by positivity
    linear_combination 2 * h + 2 * hE + 2 * this
  have hafin : a ≤ 1 / ϱ := by rw [le_div_iff₀ hϱ]; exact haϱ
  have ht0 : 0 ≤ t := abs_nonneg x
  have hx2 : x ^ 2 = t ^ 2 := (sq_abs x).symm
  have hta : t * a ≤ 1 / 1000 := by
    have h := mul_le_mul_of_nonneg_right hx ha0.le
    linear_combination h + (1 / 1000) * haϱ
  have hxa : |x * a| = t * a := by rw [abs_mul, abs_of_pos ha0]
  have hxa1 : |x * a| ≤ 1 := by rw [hxa]; linarith
  have e1 := dm26_exp_cubic hxa1
  rw [hxa] at e1
  have hM : 0 < p * Real.exp (x * a) + δ * Real.exp (x * (-1)) := by positivity
  refine (Real.log_le_sub_one_of_pos hM).trans ?_
  have hsum : δ * a + δ = a := by rw [hpdef] at hap; linear_combination -hap
  have hcub : p * (t * a) ^ 3 ≤ t ^ 2 * a / 1000 := by
    have e : p * (t * a) ^ 3 = t ^ 2 * (t * a) * (δ * a) := by rw [← hap]; ring
    have hda : δ * a ≤ a := by
      have := mul_le_mul_of_nonneg_right hδ1.le ha0.le
      linarith
    have h1 : t ^ 2 * (t * a) * (δ * a) ≤ t ^ 2 * (1 / 1000) * a := by gcongr
    rw [e]; linarith
  have hpe1 : p * Real.exp (x * a) ≤ p + δ * x + δ * a * t ^ 2 / 2 + 2 / 9 * (t ^ 2 * a / 1000) := by
    have h := mul_le_mul_of_nonneg_left e1 hp0.le
    have e : p * (1 + x * a + (x * a) ^ 2 / 2 + 2 / 9 * (t * a) ^ 3) =
        p + δ * x + δ * a * t ^ 2 / 2 + 2 / 9 * (p * (t * a) ^ 3) := by
      rw [mul_pow, hx2, ← hap]; ring
    rw [e] at h
    linear_combination h + 2 / 9 * hcub
  have hT : 0 ≤ t ^ 2 * (1 / ϱ) := by positivity
  have hTa : t ^ 2 * a ≤ t ^ 2 * (1 / ϱ) := by gcongr
  have hgoal : 0.51 * x ^ 2 / ϱ = t ^ 2 * (1 / ϱ) * 0.51 := by rw [hx2]; ring
  rw [hgoal]
  rcases le_or_gt t 1 with ht1 | ht1
  · have hx1' : |x * (-1)| = t := by rw [abs_mul]; simp [← htdef]
    have hx1 : |x * (-1)| ≤ 1 := by rw [hx1']; exact ht1
    have e2 := dm26_exp_cubic hx1
    rw [hx1', show (x * (-1)) ^ 2 = t ^ 2 by rw [← hx2]; ring] at e2
    have htδ : t ^ 3 * δ ≤ t ^ 2 * (1 / ϱ) * (2 / 1000) := by
      have h1 : t * δ * ϱ ≤ 2 / 1000 := by
        have : t * δ * ϱ ≤ (1 / 10 ^ 3 * ϱ) * δ * ϱ := by gcongr
        linear_combination this + (1 / 1000) * hδϱ
      have h2 : t * δ ≤ 2 / 1000 / ϱ := by rw [le_div_iff₀ hϱ]; exact h1
      have e : t ^ 3 * δ = t ^ 2 * (t * δ) := by ring
      have e' : t ^ 2 * (1 / ϱ) * (2 / 1000) = t ^ 2 * (2 / 1000 / ϱ) := by ring
      rw [e, e']; gcongr
    have hpe2 := mul_le_mul_of_nonneg_left e2 hδ0.le
    have e : δ * (1 + x * (-1) + t ^ 2 / 2 + 2 / 9 * t ^ 3) =
        δ - δ * x + δ * t ^ 2 / 2 + 2 / 9 * (t ^ 3 * δ) := by ring
    rw [e] at hpe2
    have hs2 : δ * a * t ^ 2 + δ * t ^ 2 = t ^ 2 * a := by linear_combination t ^ 2 * hsum
    linear_combination hpe1 + hpe2 + hs2 / 2 + (1 / 2 + 2 / 9000) * hTa + 2 / 9 * htδ +
      (0.51 - 1 / 2 - 2 / 9000 - 4 / 9000) * hT
  · have hϱbig : 1000 ≤ ϱ := by linarith
    set u := ϱ - t with hudef
    have hu0 : 999 / 1000 * ϱ ≤ u := by rw [hudef]; linarith
    have hu : 400 * ϱ ≤ Real.exp u := by
      have hu00 : 0 ≤ u := by linarith
      have h := Real.quadratic_le_exp_of_nonneg hu00
      have h2 : (999 / 1000 * ϱ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu0 2
      have h3 : 400 * ϱ ≤ (999 / 1000 * ϱ) ^ 2 / 2 := by
        nlinarith only [mul_nonneg hϱ.le (by linarith : (0:ℝ) ≤ ϱ - 1000), hϱ]
      linarith
    have hprod : δ * Real.exp t * Real.exp u = 1 := by
      rw [hδdef, ← Real.exp_add, ← Real.exp_add, hudef]; simp
    have hδet0 : 0 ≤ δ * Real.exp t := by positivity
    have hδet : 400 * ϱ * (δ * Real.exp t) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hu hδet0
      linarith
    have hδet' : 2 * (δ * Real.exp t) ≤ t ^ 2 * (1 / ϱ) * (1 / 200) := by
      have h1 : δ * Real.exp t ≤ 1 / (400 * ϱ) := by rw [le_div_iff₀ (by positivity)]; linarith
      have h2 : 1 * (1 / ϱ) ≤ t ^ 2 * (1 / ϱ) := by gcongr; nlinarith
      have e : 1 / (400 * ϱ) = 1 * (1 / ϱ) / 400 := by field_simp
      linarith
    have hneg : Real.exp (x * (-1)) ≤ Real.exp t := by
      apply Real.exp_le_exp.mpr; rw [htdef]; linarith [neg_abs_le x]
    have hpe2 : δ * Real.exp (x * (-1)) ≤ δ * Real.exp t := mul_le_mul_of_nonneg_left hneg hδ0.le
    have htx : δ * x ≤ δ * Real.exp t := by
      apply mul_le_mul_of_nonneg_left _ hδ0.le
      linarith [le_abs_self x, Real.add_one_le_exp t]
    have hda : δ * a * t ^ 2 ≤ t ^ 2 * a := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ1.le ha0.le) (sq_nonneg t)
      linear_combination this
    linear_combination hpe1 + hpe2 + htx + hda / 2 + hδet' + (1 / 2 + 2 / 9000) * hTa +
      hδ0.le + (0.51 - 1 / 2 - 2 / 9000 - 1 / 200) * hT