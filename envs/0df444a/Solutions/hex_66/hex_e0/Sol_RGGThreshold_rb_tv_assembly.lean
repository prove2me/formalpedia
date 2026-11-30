-- Prove2me | solution 1 for RGGThreshold.rb_tv_assembly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:55:15.973798+00:00
-- url     : https://prove2.me/submissions/f6f5d27d-7ce3-419c-bfe8-68c9036db10d

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory

lemma RBA_exp_sub_one_le (f : ℝ) : Real.exp f - 1 ≤ |f| * Real.exp |f| := by
  rcases le_or_gt 0 f with hf | hf
  · rw [abs_of_nonneg hf]
    have h1 : 1 - f ≤ Real.exp (-f) := by linarith [Real.add_one_le_exp (-f)]
    have h2 : Real.exp (-f) * Real.exp f = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos f]
  · have : Real.exp f - 1 < 0 := by linarith [Real.exp_lt_one_iff.mpr hf]
    have : 0 ≤ |f| * Real.exp |f| := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    linarith

theorem solution {X : Type*} [Fintype X] (μ ν q r f : X → ℝ) (E : X → Prop)
    [DecidablePred E] (δ V M ηE ηF : ℝ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hν0 : ∀ x, 0 ≤ ν x) (hμ1 : ∑ x, μ x = 1) (hν1 : ∑ x, ν x = 1)
    (hq0 : ∀ x, 0 ≤ q x) (hr0 : ∀ x, 0 ≤ r x) (hνqr : ∀ x, ν x = q x + r x)
    (hr : ∑ x, r x ≤ ηF)
    (hE : ∀ x, E x → q x ≤ μ x * Real.exp (f x + δ))
    (hEc : ∑ x, (if E x then 0 else ν x) ≤ ηE)
    (hV : ∑ x, μ x * f x ^ 2 ≤ V)
    (hM1 : ∑ x, (if E x then μ x * Real.exp (2 * f x) else 0) ≤ M)
    (hM2 : ∑ x, (if E x then μ x * Real.exp (-(2 * f x)) else 0) ≤ M)
    (hδ : 0 ≤ δ) :
    IsingLTL.BeliefProp.tvDist μ ν ≤
      Real.exp δ * Real.sqrt V * Real.sqrt (2 * M) + (Real.exp δ - 1) + ηE + ηF := by
  have heδ : 1 ≤ Real.exp δ := Real.one_le_exp hδ
  -- TV as positive part sum
  have htv : IsingLTL.BeliefProp.tvDist μ ν = ∑ x, max (ν x - μ x) 0 := by
    unfold IsingLTL.BeliefProp.tvDist
    have h0 : ∑ x, (ν x - μ x) = 0 := by rw [Finset.sum_sub_distrib, hμ1, hν1]; ring
    have : ∀ x, |μ x - ν x| = 2 * max (ν x - μ x) 0 - (ν x - μ x) := by
      intro x
      rcases le_total (ν x - μ x) 0 with h | h
      · rw [max_eq_right h, abs_of_nonneg (by linarith)]; ring
      · rw [max_eq_left h, abs_of_nonpos (by linarith)]; ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, h0, ← Finset.mul_sum]; ring
  set g : X → ℝ := fun x => if E x then
      μ x * (Real.exp δ * (|f x| * Real.exp |f x|)) + μ x * (Real.exp δ - 1) + r x else ν x
  have hpt : ∀ x, max (ν x - μ x) 0 ≤ g x := by
    intro x
    simp only [g]
    split_ifs with hx
    · have hq := hE x hx
      have hm := hμ0 x
      have hfe := RBA_exp_sub_one_le (f x)
      have hexp : Real.exp (f x + δ) - 1 = Real.exp δ * (Real.exp (f x) - 1) + (Real.exp δ - 1) := by
        rw [Real.exp_add]; ring
      have hA : μ x * (Real.exp (f x + δ) - 1) ≤
          μ x * (Real.exp δ * (|f x| * Real.exp |f x|)) + μ x * (Real.exp δ - 1) := by
        rw [hexp, mul_add]
        have := mul_le_mul_of_nonneg_left hfe (by linarith : (0:ℝ) ≤ Real.exp δ)
        have := mul_le_mul_of_nonneg_left this hm
        linarith
      have hnn : 0 ≤ μ x * (Real.exp δ * (|f x| * Real.exp |f x|)) + μ x * (Real.exp δ - 1) + r x := by
        have := hr0 x
        have : 0 ≤ μ x * (Real.exp δ * (|f x| * Real.exp |f x|)) :=
          mul_nonneg hm (mul_nonneg (by linarith) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le))
        have : 0 ≤ μ x * (Real.exp δ - 1) := mul_nonneg hm (by linarith)
        linarith
      apply max_le _ hnn
      rw [hνqr x]; nlinarith
    · exact max_le (by linarith [hμ0 x]) (hν0 x)
  -- the Cauchy–Schwarz term
  set S := ∑ x, (if E x then μ x * (|f x| * Real.exp |f x|) else 0)
  have hS : S ≤ Real.sqrt V * Real.sqrt (2 * M) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => Real.sqrt (μ x) * |f x|)
      (fun x => if E x then Real.sqrt (μ x) * Real.exp |f x| else 0)
    have h1 : ∑ x, (Real.sqrt (μ x) * |f x|) *
        (if E x then Real.sqrt (μ x) * Real.exp |f x| else 0) = S := by
      apply Finset.sum_congr rfl; intro x _
      split_ifs
      · have := Real.mul_self_sqrt (hμ0 x)
        calc Real.sqrt (μ x) * |f x| * (Real.sqrt (μ x) * Real.exp |f x|)
            = (Real.sqrt (μ x) * Real.sqrt (μ x)) * (|f x| * Real.exp |f x|) := by ring
          _ = _ := by rw [this]
      · simp
    have h2 : ∑ x, (Real.sqrt (μ x) * |f x|) ^ 2 ≤ V := by
      refine le_trans (le_of_eq ?_) hV
      apply Finset.sum_congr rfl; intro x _
      rw [mul_pow, Real.sq_sqrt (hμ0 x), sq_abs]
    have h3 : ∑ x, (if E x then Real.sqrt (μ x) * Real.exp |f x| else 0) ^ 2 ≤ 2 * M := by
      have : ∀ x, (if E x then Real.sqrt (μ x) * Real.exp |f x| else 0) ^ 2 ≤
          (if E x then μ x * Real.exp (2 * f x) else 0) +
          (if E x then μ x * Real.exp (-(2 * f x)) else 0) := by
        intro x
        split_ifs
        · rw [mul_pow, Real.sq_sqrt (hμ0 x), ← Real.exp_nat_mul]
          rw [← mul_add]
          apply mul_le_mul_of_nonneg_left _ (hμ0 x)
          rcases le_total 0 (f x) with h | h
          · rw [abs_of_nonneg h]; push_cast; linarith [Real.exp_pos (-(2 * f x))]
          · rw [abs_of_nonpos h]; push_cast
            have : (2:ℝ) * -f x = -(2 * f x) := by ring
            rw [this]; linarith [Real.exp_pos (2 * f x)]
        · simp
      calc _ ≤ ∑ x, ((if E x then μ x * Real.exp (2 * f x) else 0) +
          (if E x then μ x * Real.exp (-(2 * f x)) else 0)) := Finset.sum_le_sum fun x _ => this x
        _ ≤ 2 * M := by rw [Finset.sum_add_distrib]; linarith
    rw [h1] at hcs
    have hV0 : 0 ≤ V := le_trans (Finset.sum_nonneg fun x _ => sq_nonneg _) h2
    have hsq : S ^ 2 ≤ V * (2 * M) := by
      refine le_trans hcs ?_
      exact mul_le_mul h2 h3 (Finset.sum_nonneg fun x _ => sq_nonneg _) hV0
    rw [← Real.sqrt_mul hV0]
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt hsq)
  rw [htv]
  calc ∑ x, max (ν x - μ x) 0 ≤ ∑ x, g x := Finset.sum_le_sum fun x _ => hpt x
    _ = Real.exp δ * S + ∑ x, (if E x then μ x * (Real.exp δ - 1) else 0) +
        ∑ x, (if E x then r x else 0) + ∑ x, (if E x then 0 else ν x) := by
      simp only [g, S, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      split_ifs <;> ring
    _ ≤ Real.exp δ * (Real.sqrt V * Real.sqrt (2 * M)) + (Real.exp δ - 1) + ηF + ηE := by
      have a1 := mul_le_mul_of_nonneg_left hS (by linarith : (0:ℝ) ≤ Real.exp δ)
      have a2 : ∑ x, (if E x then μ x * (Real.exp δ - 1) else 0) ≤ Real.exp δ - 1 := by
        calc _ ≤ ∑ x, μ x * (Real.exp δ - 1) := Finset.sum_le_sum fun x _ => by
              split_ifs
              · exact le_rfl
              · exact mul_nonneg (hμ0 x) (by linarith)
          _ = _ := by rw [← Finset.sum_mul, hμ1, one_mul]
      have a3 : ∑ x, (if E x then r x else 0) ≤ ηF := le_trans (Finset.sum_le_sum fun x _ => by
          split_ifs
          · exact le_rfl
          · exact hr0 x) hr
      linarith
    _ = _ := by ring
