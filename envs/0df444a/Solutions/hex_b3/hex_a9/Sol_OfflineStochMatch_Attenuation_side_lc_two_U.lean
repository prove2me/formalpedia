-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_two_U
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:12:49.516226+00:00
-- url     : https://prove2.me/submissions/1ecf5b35-17b3-4757-98bc-a6423941b737
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_2f.hex_18.Thm_OfflineStochMatch_Attenuation_side_lc_two_cubic

namespace OfflineStochMatch.Attenuation.CubicAux

/-- `exp y ≤ 1 + y + y²/2` for `y ≤ 0`. -/
lemma exp_le_quad_of_nonpos (y : ℝ) (hy : y ≤ 0) : Real.exp y ≤ 1 + y + y ^ 2 / 2 := by
  let h : ℝ → ℝ := fun y => 1 + y + y ^ 2 / 2 - Real.exp y
  have hanti : AntitoneOn h (Set.Iic 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0) (f' := fun y => 1 + y - Real.exp y)
    · exact (by fun_prop : Continuous h).continuousOn
    · intro x _
      apply HasDerivAt.hasDerivWithinAt
      have := ((((hasDerivAt_id' x).const_add 1).fun_add ((hasDerivAt_pow 2 x).div_const 2)).fun_sub
        (Real.hasDerivAt_exp x))
      convert this using 1
      norm_num
    · intro x _; linarith [Real.add_one_le_exp x]
  have := hanti (Set.mem_Iic.2 hy) (Set.mem_Iic.2 le_rfl) hy
  simp only [h] at this
  norm_num at this
  linarith

/-- `1 + x + x²/2 + x³/6 ≤ exp x` for every real `x`. -/
lemma cubic_le_exp (x : ℝ) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  rcases le_or_gt 0 x with hx | hx
  · have := Real.sum_le_exp_of_nonneg hx 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this
    linarith
  · let g : ℝ → ℝ := fun y => Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6)
    have hanti : AntitoneOn g (Set.Iic 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
        (f' := fun y => Real.exp y - (1 + y + y ^ 2 / 2))
      · exact (by fun_prop : Continuous g).continuousOn
      · intro y _
        apply HasDerivAt.hasDerivWithinAt
        have := (Real.hasDerivAt_exp y).fun_sub ((((hasDerivAt_id' y).const_add 1).fun_add
          ((hasDerivAt_pow 2 y).div_const 2)).fun_add ((hasDerivAt_pow 3 y).div_const 6))
        convert this using 1
        norm_num; ring
      · intro y hy
        rw [interior_Iic] at hy
        linarith [exp_le_quad_of_nonpos y (le_of_lt hy)]
    have := hanti (Set.mem_Iic.2 hx.le) (Set.mem_Iic.2 le_rfl) hx.le
    simp only [g] at this
    norm_num at this
    linarith

end OfflineStochMatch.Attenuation.CubicAux

namespace OfflineStochMatch.Attenuation.CubicAux

/-- Fundamental theorem of calculus for the truncated-moment exponential. -/
lemma ftc_U (m : ℕ → ℝ) (d : ℕ) :
    ∫ v in (0 : ℝ)..1, Real.exp (-∑ k ∈ Finset.range d, v ^ (k + 1) * m k / (k + 1)) *
        ∑ k ∈ Finset.range d, v ^ k * m k
      = 1 - Real.exp (-∑ k ∈ Finset.range d, m k / (k + 1)) := by
  have hP : ∀ v : ℝ, HasDerivAt (fun v => ∑ k ∈ Finset.range d, v ^ (k + 1) * m k / (k + 1))
      (∑ k ∈ Finset.range d, v ^ k * m k) v := by
    intro v
    have := HasDerivAt.fun_sum (u := Finset.range d)
      (A := fun k v => v ^ (k + 1) * m k / (k + 1))
      (A' := fun k => ((k + 1 : ℕ) : ℝ) * v ^ k * m k / (k + 1))
      (fun k _ => ((hasDerivAt_pow (k + 1) v).mul_const (m k)).div_const _)
    refine this.congr_deriv (Finset.sum_congr rfl (fun k _ => ?_))
    have : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp
  have hF : ∀ v : ℝ, HasDerivAt (fun v => -Real.exp (-∑ k ∈ Finset.range d, v ^ (k + 1) * m k / (k + 1)))
      (Real.exp (-∑ k ∈ Finset.range d, v ^ (k + 1) * m k / (k + 1)) *
        ∑ k ∈ Finset.range d, v ^ k * m k) v := by
    intro v
    exact ((hP v).fun_neg.exp).fun_neg.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hF v)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp; ring

end OfflineStochMatch.Attenuation.CubicAux


namespace OfflineStochMatch.Attenuation.CubicAux
lemma tail_exp_le (m : ℕ → ℝ) (hm : ∀ k, 0 ≤ m k) (v : ℝ) (hv : 0 ≤ v) :
    Real.exp (-∑ k ∈ Finset.range 6, v ^ (k + 1) * m k / (k + 1)) ≤
      Real.exp (-(v * m 0) - v ^ 2 * m 1 / 2) := by
  apply Real.exp_le_exp.2
  have h : ∀ k : ℕ, 0 ≤ v ^ (k + 1) * m k / ((k : ℝ) + 1) := fun k =>
    div_nonneg (mul_nonneg (pow_nonneg hv _) (hm k)) (by positivity)
  have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast at h2 h3 h4 h5 ⊢
  norm_num at h2 h3 h4 h5 ⊢
  linarith

/-- The kill part of the patience-two inequality is bounded below by the cubic form. -/
lemma kill_part {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha1 : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ 1) (hpa : ∀ f ∈ D, 0 < p f → a f < 1) (K : ℝ)
    (U L H : ℝ → ℝ)
    (hU : ∀ v, U v = Real.exp (-∑ k ∈ Finset.range 6, (∑ g ∈ D, (v * a g) ^ (k + 1)) / (k + 1)))
    (hL : ∀ v, L v = v * K - ∑ k ∈ Finset.range 6, v ^ (k + 1) * (∑ g ∈ D, a g ^ (k + 1)) / (k + 1))
    (hH : ∀ v, H v = ∑ f ∈ D, (1 - p f) * ∑ k ∈ Finset.range 6, a f ^ (k + 1) * v ^ k) :
    (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * H v * (1 + L v + L v ^ 2 / 2 + L v ^ 3 / 6))
      - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1,
          Real.exp (-(v * ∑ g ∈ D, a g) - v ^ 2 * (∑ g ∈ D, a g ^ 2) / 2) * (v * a f) ^ 6
            / (1 - v * a f))
      ≤ 1 - U 1 - ∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, U v / (1 - v * a f) := by
  set m : ℕ → ℝ := fun k => ∑ g ∈ D, a g ^ (k + 1) with hm
  have hUm : ∀ v, U v = Real.exp (-∑ k ∈ Finset.range 6, v ^ (k + 1) * m k / (k + 1)) := by
    intro v; rw [hU]; simp only [hm, mul_pow, Finset.mul_sum]
  have hU1 : U 1 = Real.exp (-∑ k ∈ Finset.range 6, m k / (k + 1)) := by
    rw [hUm]; simp
  have hUL : ∀ v, U v = Real.exp (-(v * K)) * Real.exp (L v) := by
    intro v; rw [hUm, ← Real.exp_add, hL]; congr 1; simp only [hm]; ring
  have hUcont : Continuous U := by rw [show U = fun v => _ from funext hUm]; fun_prop
  have hHc : Continuous H := by rw [show H = fun v => _ from funext hH]; fun_prop
  have hLc : Continuous L := by rw [show L = fun v => _ from funext hL]; fun_prop
  have hftc : ∫ v in (0 : ℝ)..1, U v * ∑ k ∈ Finset.range 6, v ^ k * m k = 1 - U 1 := by
    rw [hU1, ← ftc_U m 6]
    apply intervalIntegral.integral_congr; intro v _; simp only [hUm]
  have hsplit : ∀ v, U v * ∑ k ∈ Finset.range 6, v ^ k * m k =
      U v * H v + ∑ f ∈ D, p f * (U v * ∑ k ∈ Finset.range 6, a f ^ (k + 1) * v ^ k) := by
    intro v
    simp only [hH, hm, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro g _
    apply Finset.sum_congr rfl; intro k _
    ring
  have hint1 : ∫ v in (0 : ℝ)..1, U v * ∑ k ∈ Finset.range 6, v ^ k * m k =
      (∫ v in (0 : ℝ)..1, U v * H v) +
        ∑ f ∈ D, p f * ∫ v in (0 : ℝ)..1, U v * ∑ k ∈ Finset.range 6, a f ^ (k + 1) * v ^ k := by
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_finsetSum]
    · congr 1; apply Finset.sum_congr rfl; intro f _
      rw [intervalIntegral.integral_const_mul]
    · intro f _; apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
  -- per-edge geometric split of the kill terms
  have hkill : ∀ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, U v / (1 - v * a f) =
      p f * (∫ v in (0 : ℝ)..1, U v * ∑ k ∈ Finset.range 6, a f ^ (k + 1) * v ^ k) +
        p f * a f * ∫ v in (0 : ℝ)..1, U v * (v * a f) ^ 6 / (1 - v * a f) := by
    intro f hf
    rcases eq_or_lt_of_le (hp f hf).1 with h0 | hpos
    · rw [← h0]; simp
    have haf : a f < 1 := hpa f hf hpos
    have hden : ∀ v ∈ Set.uIcc (0 : ℝ) 1, 1 - v * a f ≠ 0 := by
      intro v hv; rw [Set.uIcc_of_le zero_le_one] at hv
      have : v * a f < 1 := by nlinarith [hv.1, hv.2, (ha1 f hf).1]
      linarith
    have hi1 : IntervalIntegrable (fun v => U v * (v * a f) ^ 6 / (1 - v * a f))
        MeasureTheory.volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      exact ContinuousOn.div (by fun_prop) (by fun_prop) hden
    have hi2 : IntervalIntegrable (fun v => U v * ∑ k ∈ Finset.range 6, a f ^ (k + 1) * v ^ k)
        MeasureTheory.volume 0 1 := by apply Continuous.intervalIntegrable; fun_prop
    have hcongr : ∫ v in (0 : ℝ)..1, a f * (U v / (1 - v * a f)) =
        ∫ v in (0 : ℝ)..1, (U v * ∑ k ∈ Finset.range 6, a f ^ (k + 1) * v ^ k +
          a f * (U v * (v * a f) ^ 6 / (1 - v * a f))) := by
      apply intervalIntegral.integral_congr
      intro v hv
      have hd := hden v hv
      have hd' : 1 - a f * v ≠ 0 := by rwa [mul_comm] at hd
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      field_simp
      ring
    rw [intervalIntegral.integral_add hi2 (hi1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hcongr
    rw [mul_assoc, hcongr]; ring
  -- lower bound for the main integral
  have hmain : ∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * H v * (1 + L v + L v ^ 2 / 2 + L v ^ 3 / 6)
      ≤ ∫ v in (0 : ℝ)..1, U v * H v := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    intro v hv
    have hH0 : 0 ≤ H v := by
      rw [hH]
      apply Finset.sum_nonneg; intro f hf
      apply mul_nonneg (by linarith [(hp f hf).2])
      apply Finset.sum_nonneg; intro k _
      exact mul_nonneg (pow_nonneg (ha1 f hf).1 _) (pow_nonneg hv.1 _)
    rw [hUL]
    have := cubic_le_exp (L v)
    have he := Real.exp_pos (-(v * K))
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg he.le hH0)]
  -- upper bound for the tail integrals
  have htail : ∀ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, U v * (v * a f) ^ 6 / (1 - v * a f) ≤
      p f * a f * ∫ v in (0 : ℝ)..1,
        Real.exp (-(v * ∑ g ∈ D, a g) - v ^ 2 * (∑ g ∈ D, a g ^ 2) / 2) * (v * a f) ^ 6
          / (1 - v * a f) := by
    intro f hf
    rcases eq_or_lt_of_le (hp f hf).1 with h0 | hpos
    · rw [← h0]; simp
    have haf : a f < 1 := hpa f hf hpos
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp f hf).1 (ha1 f hf).1)
    have hden : ∀ v ∈ Set.uIcc (0 : ℝ) 1, 1 - v * a f ≠ 0 := by
      intro v hv; rw [Set.uIcc_of_le zero_le_one] at hv
      have : v * a f < 1 := by nlinarith [hv.1, hv.2, (ha1 f hf).1]
      linarith
    apply intervalIntegral.integral_mono_on zero_le_one
    · apply ContinuousOn.intervalIntegrable
      exact ContinuousOn.div (by fun_prop) (by fun_prop) hden
    · apply ContinuousOn.intervalIntegrable
      exact ContinuousOn.div (by fun_prop) (by fun_prop) hden
    intro v hv
    have hpos' : 0 < 1 - v * a f := by
      have : v * a f < 1 := by nlinarith [hv.1, hv.2, (ha1 f hf).1]
      linarith
    apply div_le_div_of_nonneg_right _ hpos'.le
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (mul_nonneg hv.1 (ha1 f hf).1) 6)
    rw [hUm]
    have hmn : ∀ k, 0 ≤ m k := fun k =>
      Finset.sum_nonneg (fun g hg => pow_nonneg (ha1 g hg).1 _)
    have := tail_exp_le m hmn v hv.1
    have e0 : m 0 = ∑ g ∈ D, a g := by simp [hm]
    have e1 : m 1 = ∑ g ∈ D, a g ^ 2 := by simp [hm]
    rw [e0, e1] at this
    exact this
  have hk : ∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, U v / (1 - v * a f) =
      ∑ f ∈ D, p f * (∫ v in (0 : ℝ)..1, U v * ∑ k ∈ Finset.range 6, a f ^ (k + 1) * v ^ k) +
        ∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, U v * (v * a f) ^ 6 / (1 - v * a f) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hkill
  have ht := Finset.sum_le_sum htail
  linarith [hftc, hint1, hk, hmain, ht]

end OfflineStochMatch.Attenuation.CubicAux

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.CubicAux in
theorem solution {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1) :
    0 ≤ 1 - Real.exp (-∑ k ∈ Finset.range 6, (∑ g ∈ D, a g ^ (k + 1)) / (k + 1))
      - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1,
          Real.exp (-∑ k ∈ Finset.range 6, (∑ g ∈ D, (v * a g) ^ (k + 1)) / (k + 1))
            / (1 - v * a f))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by
  have ha1 : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ 1 := fun g hg =>
    ⟨(ha g hg).1, (ha g hg).2.trans (Real.exp_le_one_iff.2 (by linarith [(hp g hg).1]))⟩
  have hpa : ∀ f ∈ D, 0 < p f → a f < 1 := fun f hf hpos =>
    (ha f hf).2.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
  have key := side_lc_two_cubic D a p hp ha R c K Θ hR hc hK hΘ hbud
    (fun v => v * K - ∑ k ∈ Finset.range 6, v ^ (k + 1) * (∑ g ∈ D, a g ^ (k + 1)) / (k + 1))
    (fun v => ∑ f ∈ D, (1 - p f) * ∑ k ∈ Finset.range 6, a f ^ (k + 1) * v ^ k)
    (fun v => rfl) (fun v => rfl)
  have hk := kill_part D a p hp ha1 hpa K
    (fun v => Real.exp (-∑ k ∈ Finset.range 6, (∑ g ∈ D, (v * a g) ^ (k + 1)) / (k + 1)))
    (fun v => v * K - ∑ k ∈ Finset.range 6, v ^ (k + 1) * (∑ g ∈ D, a g ^ (k + 1)) / (k + 1))
    (fun v => ∑ f ∈ D, (1 - p f) * ∑ k ∈ Finset.range 6, a f ^ (k + 1) * v ^ k)
    (fun v => rfl) (fun v => rfl) (fun v => rfl)
  simp only [one_mul] at hk
  linarith [key, hk]
