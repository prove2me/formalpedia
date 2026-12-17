-- Prove2me | solution 1 for AnonPricingLarge.single_unit_series
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:27:08.579753+00:00
-- url     : https://prove2.me/submissions/ff65942e-f38a-4b32-8a86-e120f5113cfe

import Definitions.hex_dc.hex_22.Def_AnonPricingLarge_RStar
import Definitions.hex_5b.hex_2f.Def_AnonPricingLarge_QStar
import Definitions.hex_f6.hex_30.Def_AnonPricingLarge_DStar

open MeasureTheory AnonPricingLarge Set
open scoped Topology

private lemma lam_one (x : ℝ) (hx : 1 < x) :
    lamStar 1 x = -Real.log (1 - 1/x) := by
  have hpos : 0 < 1 / x := by positivity
  have hlt : 1 / x < 1 := (div_lt_one (by linarith)).2 hx
  have harg : 0 < 1 - 1/x := by linarith
  unfold lamStar
  have hset : {l : ℝ | 0 < l ∧ poissonMinMean 1 l = 1 / x} = {-Real.log (1 - 1/x)} := by
    ext l
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, poissonMinMean, Nat.cast_one,
      Finset.sum_range_one, Nat.cast_zero, sub_zero, one_mul, pow_zero, mul_one, Nat.factorial_zero, div_one]
    constructor
    · rintro ⟨_, h⟩
      have he : Real.exp (-l) = 1 - 1/x := by linarith
      rw [← he, Real.log_exp, neg_neg]
    · rintro rfl
      exact ⟨neg_pos.mpr (Real.log_neg harg (by linarith)), by rw [neg_neg, Real.exp_log harg]; ring⟩
  rw [hset, csInf_singleton]

private lemma lam_series (x : ℝ) (hx : 1 < x) :
    HasSum (fun s : ℕ => (1/x)^(s+1) / ((s:ℝ)+1)) (lamStar 1 x) := by
  rw [lam_one x hx]
  apply Real.hasSum_pow_div_log_of_abs_lt_one
  rw [abs_of_pos (by positivity)]
  exact (div_lt_one (by linarith)).2 hx

private lemma revenue_series (x : ℝ) (hx : 1 < x) :
    DStar 1 x = 1 - 1 / x ∧ RStar 1 x = -x * Real.log (1 - 1 / x) ∧
    HasSum (fun s : ℕ => 1 / ((s : ℝ) + 1) * x ^ (-(s : ℤ))) (RStar 1 x) := by
  have hlt : 1 / x < 1 := (div_lt_one (by linarith)).2 hx
  refine ⟨?_, ?_, ?_⟩
  · rw [DStar, lam_one x hx, neg_neg, Real.exp_log (by linarith)]
  · rw [RStar, lam_one x hx]; ring
  · unfold RStar
    apply ((lam_series x hx).mul_left x).congr
    intro s
    simp [pow_succ, zpow_neg, div_eq_mul_inv, ne_of_gt (show 0 < x by linarith), mul_assoc, mul_left_comm, mul_comm]

private lemma q_series (x : ℝ) (hx : 1 < x) :
    HasSum (fun s : ℕ => (s : ℝ) / ((s : ℝ) + 1) ^ 2 * x ^ (-((s : ℤ) + 1))) (QStar 1 x) := by
  have hx0 : 0 < x := by linarith
  let f (s : ℕ) (z : ℝ) := 1 / ((s:ℝ)+1) * z ^ (-(s:ℝ)-2)
  have fi (s : ℕ) : IntegrableOn (f s) (Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) s] : -(s:ℝ)-2 < -1) hx0).const_mul _
  have val (s : ℕ) : (∫ z in Ioi x, f s z) = (1/x)^(s+1) / ((s:ℝ)+1)^2 := by
    dsimp [f]
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) s]) hx0]
    rw [show -(s:ℝ)-2+1 = -((s+1:ℕ):ℝ) by push_cast; ring, Real.rpow_neg hx0.le, Real.rpow_natCast]
    push_cast
    simp only [one_div, inv_pow]; field_simp
  have normval (s : ℕ) : (∫ z in Ioi x, ‖f s z‖) = ∫ z in Ioi x, f s z := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    have hz' : 0 < z := hx0.trans hz
    exact Real.norm_of_nonneg (by dsimp [f]; positivity)
  have summ : Summable (fun s : ℕ => ∫ z in Ioi x, ‖f s z‖) := by
    simp_rw [normval, val]
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (lam_series x hx).summable
    intro s
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) s, sq_nonneg (s:ℝ)]
  have hs := hasSum_integral_of_summable_integral_norm fi summ
  have hf (z : ℝ) (hz : x < z) : (∑' s, f s z) = lamStar 1 z / z := by
    have hz' := hx0.trans hz
    apply HasSum.tsum_eq
    apply ((lam_series z (hx.trans hz)).div_const z).congr_fun
    intro s
    dsimp [f]
    rw [show -(s:ℝ)-2 = -((s+2:ℕ):ℝ) by push_cast; ring, Real.rpow_neg hz'.le, Real.rpow_natCast]
    simp [pow_succ, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi hf] at hs
  simp_rw [val] at hs
  apply ((lam_series x hx).sub hs).congr_fun
  intro s
  simp only [Pi.sub_apply, zpow_neg, zpow_add₀ hx0.ne', zpow_natCast, zpow_one]
  rw [one_div_pow, pow_succ]
  field_simp
  ring

theorem solution (x : ℝ) (hx : 1 < x) :
    DStar 1 x = 1 - 1 / x ∧ RStar 1 x = -x * Real.log (1 - 1 / x) ∧
    HasSum (fun s : ℕ => 1 / ((s : ℝ) + 1) * x ^ (-(s : ℤ))) (RStar 1 x) ∧
    HasSum (fun s : ℕ => (s : ℝ) / ((s : ℝ) + 1) ^ 2 * x ^ (-((s : ℤ) + 1))) (QStar 1 x) := by
  obtain ⟨hd,hr,hs⟩ := revenue_series x hx
  exact ⟨hd,hr,hs,q_series x hx⟩
