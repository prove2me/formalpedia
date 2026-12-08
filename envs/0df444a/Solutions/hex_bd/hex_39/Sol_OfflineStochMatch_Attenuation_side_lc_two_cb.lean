-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_two_cb
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T14:06:28.843477+00:00
-- url     : https://prove2.me/submissions/6b2c68e1-07cd-49a4-9a0b-80d5a3190dbd

import Mathlib

namespace OfflineStochMatch.Attenuation.CBProof

open intervalIntegral

/-- `J k c = ∫₀¹ vᵏ e^{-vc} dv`. -/
noncomputable def J (k : ℕ) (c : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, v ^ k * Real.exp (-(v * c))

lemma J_zero (c : ℝ) : c * J 0 c = 1 - Real.exp (-c) := by
  unfold J
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ => -Real.exp (-(v * c))) (c * (x ^ 0 * Real.exp (-(x * c)))) x := by
    intro x _
    have h1 : HasDerivAt (fun v : ℝ => -(v * c)) (-c) x := by
      simpa using ((hasDerivAt_id' x).mul_const c).fun_neg
    exact (h1.exp).fun_neg.congr_deriv (by ring)
  have hi : IntervalIntegrable (fun x : ℝ => c * (x ^ 0 * Real.exp (-(x * c)))) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have := integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_const_mul] at this
  rw [this]; simp; ring

lemma J_succ (c : ℝ) (k : ℕ) : ((k : ℝ) + 1) * J k c - c * J (k + 1) c = Real.exp (-c) := by
  unfold J
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ => v ^ (k + 1) * Real.exp (-(v * c)))
        (((k : ℝ) + 1) * (x ^ k * Real.exp (-(x * c))) - c * (x ^ (k + 1) * Real.exp (-(x * c)))) x := by
    intro x _
    have h1 : HasDerivAt (fun v : ℝ => -(v * c)) (-c) x := by
      simpa using ((hasDerivAt_id' x).mul_const c).fun_neg
    have h2 := hasDerivAt_pow (k + 1) x
    exact (h2.fun_mul h1.exp).congr_deriv (by push_cast; ring)
  have hi1 : IntervalIntegrable (fun x : ℝ => ((k : ℝ) + 1) * (x ^ k * Real.exp (-(x * c))))
      MeasureTheory.volume 0 1 := by apply Continuous.intervalIntegrable; fun_prop
  have hi2 : IntervalIntegrable (fun x : ℝ => c * (x ^ (k + 1) * Real.exp (-(x * c))))
      MeasureTheory.volume 0 1 := by apply Continuous.intervalIntegrable; fun_prop
  have := integral_eq_sub_of_hasDerivAt hd (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at this
  rw [this]; simp

lemma J_nonneg (k : ℕ) (c : ℝ) : 0 ≤ J k c := by
  unfold J
  apply intervalIntegral.integral_nonneg zero_le_one
  intro v hv; have := hv.1; positivity

lemma J_anti (k : ℕ) {c1 c2 : ℝ} (h : c1 ≤ c2) : J k c2 ≤ J k c1 := by
  unfold J
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  intro v hv
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hv.1 k)
  apply Real.exp_le_exp.2; nlinarith [hv.1]

lemma exp_le_chord (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Real.exp t ≤ 1 + (Real.exp 1 - 1) * t := by
  have := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at this
  linarith

lemma kf_le (B x : ℝ) (hB : 9/5 ≤ B + x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ v in (0:ℝ)..1, Real.exp (-(v * B))) ≤ J 0 (9/5) + (Real.exp 1 - 1) * x * J 1 (9/5) := by
  have e : J 0 (9/5) + (Real.exp 1 - 1) * x * J 1 (9/5)
      = ∫ v in (0:ℝ)..1, Real.exp (-(v * (9/5))) * (1 + (Real.exp 1 - 1) * (v * x)) := by
    unfold J
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_congr; intro v _; simp only [pow_zero, pow_one]; ring
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
  rw [e]
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  intro v hv
  have h1 : Real.exp (-(v * B)) = Real.exp (-(v * (B + x))) * Real.exp (v * x) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1]
  apply mul_le_mul
  · apply Real.exp_le_exp.2; nlinarith [hv.1]
  · apply exp_le_chord
    · exact mul_nonneg hv.1 hx0
    · nlinarith [hv.1, hv.2]
  · positivity
  · positivity

lemma int_Ps (K Θ : ℝ) :
    (∫ v in (0:ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ)) = J 0 K + Θ * J 1 K := by
  unfold J
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr; intro v _; simp only [pow_zero, pow_one]; ring
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop

lemma int_Ps1 (K Θ : ℝ) :
    (∫ v in (0:ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ)) = J 1 K + Θ * J 2 K := by
  unfold J
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr; intro v _; simp only [pow_one]; ring
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop

lemma int_Ph1 (K : ℝ) : (∫ v in (0:ℝ)..1, v * Real.exp (-(v * K))) = J 1 K := by
  unfold J; simp only [pow_one]

lemma int_psi (K : ℝ) : (∫ v in (0:ℝ)..1, Real.exp (-(v * K))) = J 0 K := by
  unfold J; simp only [pow_zero, one_mul]

lemma edge_facts (a p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a ≤ a / (1 - p * a / 2) ∧ p * a * a ≤ 2 * (a / (1 - p * a / 2) - a) ∧
    a / (1 - p * a / 2) - a ≤ p * (a / (1 - p * a / 2)) / 2 ∧
    0 ≤ a * (1 - a) / (1 - p * a / 2) ^ 2 := by
  have hpa : 0 ≤ p * a := mul_nonneg hp0 ha0
  have hpa1 : p * a ≤ 1 := by nlinarith
  have hq : 0 < 1 - p * a / 2 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hq]; nlinarith
  · have : a + p * a * a / 2 ≤ a / (1 - p * a / 2) := by
      rw [le_div_iff₀ hq]; nlinarith [mul_nonneg hpa (mul_nonneg hpa ha0)]
    linarith
  · have : a / (1 - p * a / 2) * (1 - p / 2) ≤ a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hq]; nlinarith [mul_nonneg hpa (sub_nonneg.2 ha1)]
    nlinarith
  · apply div_nonneg (mul_nonneg ha0 (by linarith)) (sq_nonneg _)

lemma e2_bounds : (0.1353352 : ℝ) ≤ Real.exp (-2) ∧ Real.exp (-2) ≤ 0.1353353 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hy := Real.exp_pos (-2)
  have hm : Real.exp (-2) * (Real.exp 1 * Real.exp 1) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have hzl : (2.7182818283 : ℝ) ^ 2 < Real.exp 1 * Real.exp 1 := by nlinarith
  have hzu : Real.exp 1 * Real.exp 1 < (2.7182818286 : ℝ) ^ 2 := by nlinarith
  constructor
  · nlinarith [mul_lt_mul_of_pos_left hzu hy]
  · nlinarith [mul_lt_mul_of_pos_left hzl hy]

lemma e18_bounds : (0.1353352 : ℝ) * 1.2 ≤ Real.exp (-(9/5)) ∧
    Real.exp (-(9/5)) ≤ 0.1353353 * 1.25 := by
  obtain ⟨l2, u2⟩ := e2_bounds
  have hs : Real.exp (-(9/5)) = Real.exp (-2) * Real.exp (1/5) := by
    rw [← Real.exp_add]; norm_num
  have hl : (1.2 : ℝ) ≤ Real.exp (1/5) := by
    have := Real.add_one_le_exp (1/5 : ℝ); linarith
  have hu : Real.exp (1/5) ≤ (1.25 : ℝ) := by
    have := Real.exp_bound_div_one_sub_of_interval' (x := (1/5 : ℝ)) (by norm_num) (by norm_num)
    have h : (1 : ℝ) / (1 - 1/5) = 1.25 := by norm_num
    linarith
  rw [hs]
  constructor
  · exact mul_le_mul l2 hl (by norm_num) (Real.exp_pos _).le
  · exact mul_le_mul u2 hu (Real.exp_pos _).le (by norm_num)

/-- The one-variable inequality for `G(K) = 1 - J₀(K) - (K+1) J₁(K)` on `[9/5, 2]`. -/
lemma G_bound (K : ℝ) (hK1 : 9/5 ≤ K) (hK2 : K ≤ 2) :
    (11/20 : ℝ) * (K - 9/5) ≤ 1 - J 0 K - K * J 1 K - J 1 K := by
  have hKpos : 0 < K := by linarith
  have h0 := J_zero K
  have h1 := J_succ K 0
  simp only [Nat.cast_zero, zero_add, one_mul] at h1
  set E := Real.exp (-K) with hE
  have hEl : 0.1353352 * (3 - K) ≤ E := by
    have hs : E = Real.exp (-2) * Real.exp (2 - K) := by rw [hE, ← Real.exp_add]; ring_nf
    have := Real.add_one_le_exp (2 - K)
    rw [hs]
    calc (0.1353352 : ℝ) * (3 - K) ≤ Real.exp (-2) * (3 - K) :=
          mul_le_mul_of_nonneg_right e2_bounds.1 (by linarith)
      _ ≤ Real.exp (-2) * Real.exp (2 - K) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hpoly : K ^ 2 * (1 - J 0 K - K * J 1 K - J 1 K)
      = K ^ 2 - 2 * K - 1 + E * (K ^ 2 + 3 * K + 1) := by
    linear_combination (-(2 * K + 1)) * h0 + (K * (K + 1)) * h1
  have hP : (11/20 : ℝ) * (K - 9/5) * K ^ 2 ≤ K ^ 2 - 2 * K - 1 + E * (K ^ 2 + 3 * K + 1) := by
    have hq : 0 ≤ K ^ 2 + 3 * K + 1 := by positivity
    have := mul_le_mul_of_nonneg_right hEl hq
    nlinarith [mul_nonneg (sub_nonneg.2 hK1) (sub_nonneg.2 hK2),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hK1) (sub_nonneg.2 hK2)) hKpos.le]
  apply le_of_mul_le_mul_right (a := K ^ 2) _ (by positivity)
  rw [mul_comm (1 - J 0 K - K * J 1 K - J 1 K), hpoly]; exact hP

lemma expA_le (A K : ℝ) (hA9 : 9/5 ≤ A) (hKA0 : 0 ≤ K - A) :
    Real.exp (-A) ≤ Real.exp (-K) + (K - A) * Real.exp (-(9/5)) := by
  have hs : Real.exp (-K) = Real.exp (-A) * Real.exp (-(K - A)) := by
    rw [← Real.exp_add]; ring_nf
  have h1 := Real.add_one_le_exp (-(K - A))
  have h2 : Real.exp (-A) ≤ Real.exp (-(9/5)) := Real.exp_le_exp.2 (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 hKA0
  have hpos := Real.exp_pos (-A)
  have h4 := mul_le_mul_of_nonneg_left h1 hpos.le
  have h5 : Real.exp (-A) * (-(K - A) + 1) = Real.exp (-A) - (K - A) * Real.exp (-A) := by ring
  rw [hs]; linarith

end OfflineStochMatch.Attenuation.CBProof

open OfflineStochMatch.Attenuation.CBProof in
theorem solution {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1)
    (hRhigh : 9 / 5 ≤ R) :
    0 ≤ 1 - Real.exp (-∑ g ∈ D, a g)
      - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, Real.exp (-(v * ∑ g ∈ D.erase f, a g)))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by
  have hRpos : 0 < R := by linarith
  have hc1 : c = 1 / R := by rw [hc, if_neg (by linarith)]
  have hcR : c * R = 1 := by rw [hc1]; field_simp
  have hΘ1 : Θ = 1 := by rw [hΘ, hcR]
  subst hΘ1
  have hc0 : 0 ≤ c := by rw [hc1]; positivity
  have hc1' : c ≤ 1 := by rw [hc1, div_le_one hRpos]; linarith
  rw [int_Ps, int_Ps1, int_Ph1, int_psi]
  have ha1 : ∀ f ∈ D, a f ≤ 1 := fun f hf =>
    (ha f hf).2.trans (Real.exp_le_one_iff.2 (by linarith [(hp f hf).1]))
  have hE := fun f (hf : f ∈ D) =>
    edge_facts (a f) (p f) (hp f hf).1 (hp f hf).2 (ha f hf).1 (ha1 f hf)
  set A := ∑ g ∈ D, a g with hA_def
  -- aggregate identities
  have hKR : K - R = ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) := by
    rw [hK, hR, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro f _; ring
  have hKA : K - A = ∑ f ∈ D, (a f / (1 - p f * a f / 2) - a f) := by
    rw [hK, hA_def, ← Finset.sum_sub_distrib]
  have hKR0 : 0 ≤ K - R := by
    rw [hKR]; exact Finset.sum_nonneg fun f hf =>
      mul_nonneg (hp f hf).1 (le_trans (ha f hf).1 (hE f hf).1)
  have hKA0 : 0 ≤ K - A := by
    rw [hKA]; exact Finset.sum_nonneg fun f hf => sub_nonneg.2 (hE f hf).1
  have hxP : K - A ≤ (K - R) / 2 := by
    rw [hKA, hKR, Finset.sum_div]; exact Finset.sum_le_sum fun f hf => (hE f hf).2.2.1
  have hK2 : K ≤ 2 := by
    have : (1 - c) * R = R - 1 := by rw [sub_mul, hcR]; ring
    rw [this, ← hKR] at hbud; linarith
  have hA9 : 9 / 5 ≤ A := by linarith
  have hK9 : 9 / 5 ≤ K := by linarith
  -- J facts
  have j0K := J_nonneg 0 K
  have j1K := J_nonneg 1 K
  have j2K := J_nonneg 2 K
  have j0s := J_nonneg 0 (9/5)
  have j1s := J_nonneg 1 (9/5)
  have hJK1 := J_succ K 1
  norm_num at hJK1
  have hJs0 := J_zero (9/5)
  have hJs1 := J_succ (9/5) 0
  simp only [Nat.cast_zero, zero_add, one_mul] at hJs1
  have hJ20 := J_zero 2
  have hJ21 := J_succ 2 0
  simp only [Nat.cast_zero, zero_add, one_mul] at hJ21
  have hm0 := J_anti 0 hK2
  have hm1 := J_anti 1 hK2
  obtain ⟨l2, u2⟩ := e2_bounds
  obtain ⟨l18, u18⟩ := e18_bounds
  have he1 := Real.exp_one_lt_d9
  have he1' := Real.exp_one_gt_d9
  -- the correction sum
  have hcorr : (K - A) * (J 0 K + 1 * J 1 K) - (K * (J 1 K + 1 * J 2 K) - c * R * J 1 K) ≤
      ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) * (J 0 K + 1 * J 1 K)
        - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
          ((J 1 K + 1 * J 2 K) - c * (1 - p f) * J 1 K)) := by
    have heq : ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) * (J 0 K + 1 * J 1 K)
        - a f / (1 - p f * a f / 2) * ((J 1 K + 1 * J 2 K) - c * (1 - p f) * J 1 K))
        = (K - A) * (J 0 K + 1 * J 1 K) - (K * (J 1 K + 1 * J 2 K) - c * R * J 1 K) := by
      have : ∀ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) * (J 0 K + 1 * J 1 K)
          - a f / (1 - p f * a f / 2) * ((J 1 K + 1 * J 2 K) - c * (1 - p f) * J 1 K))
          = (J 0 K + 1 * J 1 K) * (a f / (1 - p f * a f / 2) - a f)
            - (J 1 K + 1 * J 2 K) * (a f / (1 - p f * a f / 2))
            + (c * J 1 K) * ((1 - p f) * (a f / (1 - p f * a f / 2))) := by
        intro f _; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← hKA, ← hK, ← hR]
      ring
    rw [← heq]
    apply Finset.sum_le_sum
    intro f hf
    have hY : 0 ≤ (J 1 K + 1 * J 2 K) - c * (1 - p f) * J 1 K := by
      have h1 : c * (1 - p f) ≤ 1 := by
        nlinarith [(hp f hf).1, (hp f hf).2]
      nlinarith [mul_le_mul_of_nonneg_right h1 j1K]
    have := mul_le_mul_of_nonneg_right
      (sub_le_self (a f / (1 - p f * a f / 2)) (hE f hf).2.2.2) hY
    linarith
  -- the kill sum
  have hkill : (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, Real.exp (-(v * ∑ g ∈ D.erase f, a g)))
      ≤ (K - R) * J 0 (9/5) + ((Real.exp 1 - 1) * J 1 (9/5)) * (2 * (K - A)) := by
    rw [hKR, hKA, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro f hf
    have hsum := Finset.sum_erase_add D a hf
    have hk := kf_le (∑ g ∈ D.erase f, a g) (a f) (by rw [hsum]; exact hA9)
      (ha f hf).1 (ha1 f hf)
    have hpa : 0 ≤ p f * a f := mul_nonneg (hp f hf).1 (ha f hf).1
    have h1 := mul_le_mul_of_nonneg_left hk hpa
    have hEJ : 0 ≤ (Real.exp 1 - 1) * J 1 (9/5) := mul_nonneg (by linarith) j1s
    have hpk : p f * a f ≤ p f * (a f / (1 - p f * a f / 2)) :=
      mul_le_mul_of_nonneg_left (hE f hf).1 (hp f hf).1
    have h2 := mul_le_mul_of_nonneg_right hpk j0s
    have h3 := mul_le_mul_of_nonneg_left (hE f hf).2.1 hEJ
    have h4 : p f * a f * (J 0 (9/5) + (Real.exp 1 - 1) * a f * J 1 (9/5))
        = p f * a f * J 0 (9/5) + (Real.exp 1 - 1) * J 1 (9/5) * (p f * a f * a f) := by ring
    linarith
  -- 1 - e^{-A}
  have hexpA : Real.exp (-A) ≤ Real.exp (-K) + (K - A) * Real.exp (-(9/5)) :=
    expA_le A K hA9 hKA0
  have hG := G_bound K hK9 hK2
  -- product bounds
  have p1 := mul_le_mul_of_nonneg_left u18 hKA0
  have p2 := mul_le_mul_of_nonneg_left (add_le_add hm0 hm1) hKA0
  have hJ0s : J 0 (9/5) ≤ (1 - 0.1353352 * 1.2) * (5/9) := by linarith
  have hJ1s : J 1 (9/5) ≤ (1 - 2.8 * (0.1353352 * 1.2)) / 3.24 := by linarith
  have p3 := mul_le_mul_of_nonneg_left hJ0s hKR0
  have hEJ : (Real.exp 1 - 1) * J 1 (9/5) ≤ 1.7182818286 * ((1 - 2.8 * (0.1353352 * 1.2)) / 3.24) :=
    mul_le_mul (by linarith) hJ1s j1s (by norm_num)
  have p4 := mul_le_mul_of_nonneg_right hEJ (by linarith : (0:ℝ) ≤ 2 * (K - A))
  have hJ2l : J 0 2 + J 1 2 ≥ (3 - 5 * 0.1353353) / 4 := by linarith
  have p5 := mul_le_mul_of_nonneg_left hJ2l hKA0
  rw [hcR] at hcorr
  linarith
