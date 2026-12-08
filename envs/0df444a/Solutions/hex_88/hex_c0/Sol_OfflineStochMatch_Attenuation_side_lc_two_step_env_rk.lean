-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_two_step_env_rk
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T20:38:21.924378+00:00
-- url     : https://prove2.me/submissions/23a61adc-55b2-4623-ba4e-167d70841733

import Mathlib
import Theorems.hex_6a.hex_d0.Thm_OfflineStochMatch_Attenuation_side_lc_two_step_env_rkA
import Theorems.hex_2f.hex_91.Thm_OfflineStochMatch_Attenuation_side_lc_two_step_env_rkB

namespace OfflineStochMatch.Attenuation.RkRedProof

open intervalIntegral

/-- Exponential convexity along a segment, at a nonnegative scale `v`. -/
lemma exp_chord (v x y t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-(v * ((1 - t) * x + t * y))) ≤
      (1 - t) * Real.exp (-(v * x)) + t * Real.exp (-(v * y)) := by
  have h := convexOn_exp.2 (Set.mem_univ (-(v * x))) (Set.mem_univ (-(v * y)))
    (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul] at h
  have he : -(v * ((1 - t) * x + t * y)) = (1 - t) * -(v * x) + t * -(v * y) := by ring
  rw [he]; exact h

/-- Pointwise comparison of the `[0,1]` integrands. -/
lemma pw (a p κ kd r K K1 t v : ℝ) (hr : r = 1 - p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hκa : a ≤ κ)
    (hkd : kd ≤ κ) (hκ0 : 0 ≤ κ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hK : K = (1 - t) * κ + t * K1) (hKK1 : K ≤ K1) (hv0 : 0 ≤ v) :
    (1 - t) * (r * (a - κ * Real.exp (-(v * κ)))
        + (κ - a) * (Real.exp (-(v * K1)) * (1 + v * (r * κ)))
        - (κ - kd) * (v * Real.exp (-(v * κ)) * (1 + v * (r * κ))
            - r * (v * Real.exp (-(v * κ)))))
      + t * ((1 - v * (K1 - κ)) * (r * (a - κ * Real.exp (-(v * κ))))
        + (κ - a) * (Real.exp (-(v * K1)) * (1 + v * (r * κ)))
        - (κ - kd) * (v * Real.exp (-(v * K1)) * (1 + v * (r * κ))
            - r * (v * Real.exp (-(v * K1)))))
    ≤ (1 - v * (K - κ)) * (r * (a - κ * Real.exp (-(v * κ))))
        + (κ - a) * (Real.exp (-(v * K)) * (1 + v * (r * κ)))
        - (κ - kd) * (v * Real.exp (-(v * K)) * (1 + v * (r * κ))
            - r * (v * Real.exp (-(v * K)))) := by
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hch : Real.exp (-(v * K)) ≤ (1 - t) * Real.exp (-(v * κ)) + t * Real.exp (-(v * K1)) := by
    rw [hK]; exact exp_chord v κ K1 t ht0 ht1
  have hmono : Real.exp (-(v * K1)) ≤ Real.exp (-(v * K)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hc1 : 0 ≤ (κ - a) * (1 + v * (r * κ)) := by
    apply mul_nonneg (by linarith); have := mul_nonneg hv0 (mul_nonneg hr0 hκ0); linarith
  have hc2 : 0 ≤ (κ - kd) * (v * (1 + v * (r * κ)) - r * v) := by
    apply mul_nonneg (by linarith)
    have : v * (1 + v * (r * κ)) - r * v = p * v + r * κ * v ^ 2 := by rw [hr]; ring
    rw [this]
    nlinarith [mul_nonneg (mul_nonneg hr0 hκ0) (sq_nonneg v), mul_nonneg hp0 hv0]
  have hX : K - κ = t * (K1 - κ) := by rw [hK]; ring
  rw [hX]
  have e1 := mul_le_mul_of_nonneg_left hmono hc1
  have e2 := mul_le_mul_of_nonneg_left hch hc2
  nlinarith [e1, e2]

lemma comb4 (f1 f3 f4 f5 : ℝ → ℝ) (c d r : ℝ)
    (h1 : IntervalIntegrable f1 MeasureTheory.volume 0 1)
    (h3 : IntervalIntegrable f3 MeasureTheory.volume 0 1)
    (h4 : IntervalIntegrable f4 MeasureTheory.volume 0 1)
    (h5 : IntervalIntegrable f5 MeasureTheory.volume 0 1) :
    (∫ v in (0 : ℝ)..1, f1 v) + (c * (∫ v in (0 : ℝ)..1, f3 v)
      - d * ((∫ v in (0 : ℝ)..1, f4 v) - r * (∫ v in (0 : ℝ)..1, f5 v)))
    = ∫ v in (0 : ℝ)..1, (f1 v + c * f3 v - d * (f4 v - r * f5 v)) := by
  rw [intervalIntegral.integral_sub (h1.add (h3.const_mul c)) ((h4.sub (h5.const_mul r)).const_mul d),
    intervalIntegral.integral_add h1 (h3.const_mul c), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h4 (h5.const_mul r),
    intervalIntegral.integral_const_mul]
  ring

lemma cont_ii (f : ℝ → ℝ) (hf : Continuous f) (x y : ℝ) :
    IntervalIntegrable f MeasureTheory.volume x y := hf.intervalIntegrable x y

/-- Combined form of the `[0,1]` part of the expression at a general `K`. -/
lemma combK (a κ kd r K : ℝ) :
    (∫ v in (0 : ℝ)..1, (1 - v * (K - κ)) * (r * (a - κ * Real.exp (-(v * κ)))))
      + ((κ - a) * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * (r * κ)))
        - (κ - kd) * ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * (r * κ)))
          - r * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)))))
    = ∫ v in (0 : ℝ)..1, ((1 - v * (K - κ)) * (r * (a - κ * Real.exp (-(v * κ))))
        + (κ - a) * (Real.exp (-(v * K)) * (1 + v * (r * κ)))
        - (κ - kd) * (v * Real.exp (-(v * K)) * (1 + v * (r * κ))
            - r * (v * Real.exp (-(v * K))))) := by
  have := comb4 (fun v => (1 - v * (K - κ)) * (r * (a - κ * Real.exp (-(v * κ)))))
    (fun v => Real.exp (-(v * K)) * (1 + v * (r * κ)))
    (fun v => v * Real.exp (-(v * K)) * (1 + v * (r * κ)))
    (fun v => v * Real.exp (-(v * K))) (κ - a) (κ - kd) r
    (cont_ii _ (by fun_prop) 0 1) (cont_ii _ (by fun_prop) 0 1)
    (cont_ii _ (by fun_prop) 0 1) (cont_ii _ (by fun_prop) 0 1)
  simpa using this

/-- Combined form of the lower endpoint expression. -/
lemma combB (a κ kd r K1 : ℝ) :
    (∫ v in (0 : ℝ)..1, r * (a - κ * Real.exp (-(v * κ))))
      + ((κ - a) * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K1)) * (1 + v * (r * κ)))
        - (κ - kd) * ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * κ)) * (1 + v * (r * κ)))
          - r * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * κ)))))
    = ∫ v in (0 : ℝ)..1, (r * (a - κ * Real.exp (-(v * κ)))
        + (κ - a) * (Real.exp (-(v * K1)) * (1 + v * (r * κ)))
        - (κ - kd) * (v * Real.exp (-(v * κ)) * (1 + v * (r * κ))
            - r * (v * Real.exp (-(v * κ))))) := by
  have := comb4 (fun v => r * (a - κ * Real.exp (-(v * κ))))
    (fun v => Real.exp (-(v * K1)) * (1 + v * (r * κ)))
    (fun v => v * Real.exp (-(v * κ)) * (1 + v * (r * κ)))
    (fun v => v * Real.exp (-(v * κ))) (κ - a) (κ - kd) r
    (cont_ii _ (by fun_prop) 0 1) (cont_ii _ (by fun_prop) 0 1)
    (cont_ii _ (by fun_prop) 0 1) (cont_ii _ (by fun_prop) 0 1)
  simpa using this

/-- The `[0, p/2]` error term at `K` is at most `t` times its value at `K1`. -/
lemma err_le (a p κ r K K1 t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a)
    (hw : 0 ≤ r * (κ - a)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hX : K - κ = t * (K1 - κ)) :
    (∫ v in (0 : ℝ)..(p / 2), ((v * (K - κ)) ^ 2
          + 2 * ((v * a / 2 * (1 - v) + v ^ 2 * a ^ 2 / 4) * (K - κ))) * (r * (κ - a)))
      ≤ t * ∫ v in (0 : ℝ)..(p / 2), ((v * (K1 - κ)) ^ 2
          + 2 * ((v * a / 2 * (1 - v) + v ^ 2 * a ^ 2 / 4) * (K1 - κ))) * (r * (κ - a)) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith)
    (cont_ii _ (by fun_prop) _ _) (cont_ii _ (by fun_prop) _ _)
  intro v hv
  obtain ⟨hv0, hv1⟩ := hv
  have hv1' : v ≤ 1 := by linarith
  have hM : 0 ≤ v * a / 2 * (1 - v) + v ^ 2 * a ^ 2 / 4 := by
    have := mul_nonneg (mul_nonneg hv0 ha0) (sub_nonneg.2 hv1')
    nlinarith [sq_nonneg (v * a)]
  rw [hX]
  have hq : 0 ≤ (v * (K1 - κ)) ^ 2 * (t - t ^ 2) := by
    apply mul_nonneg (sq_nonneg _); nlinarith
  have hq2 := mul_nonneg hq hw
  nlinarith [hq2]

/-- The abstract K-reduction: the expression is bounded below by a convex combination of the
two endpoint expressions. -/
lemma red (a p κ kd r K K1 : ℝ) (hr : r = 1 - p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a)
    (hκa : a ≤ κ) (hkd : kd ≤ κ) (hK0 : κ ≤ K) (hKK1 : K ≤ K1)
    (hA : 0 ≤ (∫ v in (0 : ℝ)..1, (1 - v * (K1 - κ)) * (r * (a - κ * Real.exp (-(v * κ)))))
      - (∫ v in (0 : ℝ)..(p / 2), ((v * (K1 - κ)) ^ 2
          + 2 * ((v * a / 2 * (1 - v) + v ^ 2 * a ^ 2 / 4) * (K1 - κ))) * (r * (κ - a)))
      + ((κ - a) * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K1)) * (1 + v * (r * κ)))
        - (κ - kd) * ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K1)) * (1 + v * (r * κ)))
          - r * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K1))))))
    (hB : 0 ≤ (∫ v in (0 : ℝ)..1, r * (a - κ * Real.exp (-(v * κ))))
      + ((κ - a) * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K1)) * (1 + v * (r * κ)))
        - (κ - kd) * ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * κ)) * (1 + v * (r * κ)))
          - r * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * κ)))))) :
    0 ≤ (∫ v in (0 : ℝ)..1, (1 - v * (K - κ)) * (r * (a - κ * Real.exp (-(v * κ)))))
      - (∫ v in (0 : ℝ)..(p / 2), ((v * (K - κ)) ^ 2
          + 2 * ((v * a / 2 * (1 - v) + v ^ 2 * a ^ 2 / 4) * (K - κ))) * (r * (κ - a)))
      + ((κ - a) * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * (r * κ)))
        - (κ - kd) * ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * (r * κ)))
          - r * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by
  rcases eq_or_lt_of_le (hK0.trans hKK1) with h | h
  · have hKe : K = K1 := by linarith
    subst hKe; exact hA
  have hd : 0 < K1 - κ := by linarith
  set t := (K - κ) / (K1 - κ) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
  have hX : K - κ = t * (K1 - κ) := by rw [ht]; field_simp
  have hK : K = (1 - t) * κ + t * K1 := by linarith
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hw : 0 ≤ r * (κ - a) := mul_nonneg hr0 (by linarith)
  have hE := err_le a p κ r K K1 t hp0 hp1 ha0 hw ht0 ht1 hX
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (cont_ii _ (by fun_prop) 0 1) (cont_ii _ (by fun_prop) 0 1)
    (fun v hv => pw a p κ kd r K K1 t v hr hp0 hp1 hκa hkd (ha0.trans hκa) ht0 ht1 hK hKK1 hv.1)
  rw [intervalIntegral.integral_add (cont_ii _ (by fun_prop) 0 1) (cont_ii _ (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  rw [← combB a κ kd r K1] at hmono
  have hcA := combK a κ kd r K1
  have hcK := combK a κ kd r K
  rw [← hcA, ← hcK] at hmono
  nlinarith [mul_nonneg (sub_nonneg.2 ht1) hB, mul_nonneg ht0 hA]

end OfflineStochMatch.Attenuation.RkRedProof

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.RkRedProof

theorem solution (a p K : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha0 : 1 / 100000 < a) (ha1 : a ≤ Real.exp (-(p / 2)))
    (hK0 : a / (1 - p * a / 2) ≤ K) (hK1 : K ≤ 1 + (1 - p) * (a / (1 - p * a / 2))) :
    0 ≤ (∫ v in (0 : ℝ)..1, (1 - v * (K - a / (1 - p * a / 2))) *
          ((1 - p) * (a - a / (1 - p * a / 2) * Real.exp (-(v * (a / (1 - p * a / 2)))))))
      - (∫ v in (0 : ℝ)..(p / 2), ((v * (K - a / (1 - p * a / 2))) ^ 2
          + 2 * ((v * a / 2 * (1 - v) + v ^ 2 * a ^ 2 / 4) * (K - a / (1 - p * a / 2))))
        * ((1 - p) * (a / (1 - p * a / 2) - a)))
      + ((a / (1 - p * a / 2) - a) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * ((1 - p) * (a / (1 - p * a / 2)))))
          - (a / (1 - p * a / 2) - a * (1 - a) / (1 - p * a / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * ((1 - p) * (a / (1 - p * a / 2)))))
              - (1 - p) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by
  have hapos : 0 < a := lt_trans (by norm_num) ha0
  have hexp : Real.exp (-(p / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have ha1' : a ≤ 1 := ha1.trans hexp
  have hq : 0 < 1 - p * a / 2 := by nlinarith
  have hq1 : 1 - p * a / 2 ≤ 1 := by nlinarith
  have hκa : a ≤ a / (1 - p * a / 2) := by
    rw [le_div_iff₀ hq]; nlinarith
  have hkd : a * (1 - a) / (1 - p * a / 2) ^ 2 ≤ a / (1 - p * a / 2) := by
    rw [div_le_div_iff₀ (by positivity) hq]
    have : a * (1 - a) ≤ a * (1 - p * a / 2) := by
      apply mul_le_mul_of_nonneg_left _ hapos.le; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hq.le]
  exact red a p (a / (1 - p * a / 2)) (a * (1 - a) / (1 - p * a / 2) ^ 2) (1 - p) K
    (1 + (1 - p) * (a / (1 - p * a / 2))) rfl hp0 hp1 hapos.le hκa hkd hK0 hK1
    (side_lc_two_step_env_rkA a p hp0 hp1 ha0 ha1) (side_lc_two_step_env_rkB a p hp0 hp1 ha0 ha1)
