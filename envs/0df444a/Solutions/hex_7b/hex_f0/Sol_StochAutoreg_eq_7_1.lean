-- Prove2me | solution 1 for StochAutoreg.eq_7_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:41:12.418208+00:00
-- url     : https://prove2.me/submissions/9c9638eb-aaff-444b-b0b2-bd78cea6c42d

import Mathlib
import Definitions.hex_40.hex_02.Def_StochAutoreg_majF
import Definitions.hex_25.hex_8b.Def_StochAutoreg_AmpData
import Definitions.hex_7b.hex_1e.Def_StochAutoreg_klBernE

open StochAutoreg

theorem E71_odd (n : ℕ) (t : ℝ) : majF (2 * n + 1) t =
    ∑ i ∈ Finset.range (n + 1), ((2 * n + 1).choose (n + 1 + i) : ℝ) * (1 / 2 + t) ^ (n + 1 + i) *
      (1 / 2 - t) ^ (n - i) := by
  unfold majF
  have h : (Finset.range (2 * n + 1 + 1)).filter (fun k => 2 * n + 1 < 2 * k) =
      Finset.Ico (n + 1) (2 * n + 2) := by
    ext k; simp; omega
  rw [h, Finset.sum_Ico_eq_sum_range]
  have : 2 * n + 2 - (n + 1) = n + 1 := by omega
  rw [this]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have : 2 * n + 1 - (n + 1 + i) = n - i := by omega
  rw [this]

theorem E71_zero (n : ℕ) : majF (2 * n + 1) 0 = 1 / 2 := by
  rw [E71_odd]
  have h1 : ∀ i ∈ Finset.range (n + 1), ((2 * n + 1).choose (n + 1 + i) : ℝ) * (1 / 2 + 0) ^ (n + 1 + i) *
      (1 / 2 - 0) ^ (n - i) = (1 / 2) ^ (2 * n + 1) * ((2 * n + 1).choose (n - i) : ℝ) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have e : (2 * n + 1).choose (n + 1 + i) = (2 * n + 1).choose (n - i) := by
      rw [← Nat.choose_symm (by omega)]
      congr 1; omega
    rw [e, add_zero, sub_zero, mul_assoc, ← pow_add]
    have : n + 1 + i + (n - i) = 2 * n + 1 := by omega
    rw [this]; ring
  have hrefl := Finset.sum_range_reflect (fun j => ((2 * n + 1).choose j : ℝ)) (n + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hrefl]
  have := Nat.sum_range_choose_halfway n
  have h2 : (∑ j ∈ Finset.range (n + 1), ((2 * n + 1).choose j : ℝ)) = 4 ^ n := by
    exact_mod_cast this
  rw [h2, pow_succ, pow_mul]
  have : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
  rw [this, mul_right_comm, ← mul_pow]
  norm_num

theorem E71_term (c : ℝ) (a b : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => c * (1 / 2 + t) ^ a * (1 / 2 - t) ^ b)
      (c * (a * (1 / 2 + t) ^ (a - 1)) * (1 / 2 - t) ^ b +
        c * (1 / 2 + t) ^ a * (b * (1 / 2 - t) ^ (b - 1) * (-1))) t := by
  have h1 : HasDerivAt (fun t : ℝ => (1 / 2 + t) ^ a) (a * (1 / 2 + t) ^ (a - 1)) t := by
    have := ((hasDerivAt_id' t).const_add (1 / 2 : ℝ)).fun_pow a
    exact this.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => (1 / 2 - t) ^ b) (b * (1 / 2 - t) ^ (b - 1) * (-1)) t := by
    have := ((hasDerivAt_id' t).const_sub (1 / 2 : ℝ)).fun_pow b
    exact this.congr_deriv (by ring)
  exact (h1.const_mul c).mul h2

theorem E71_deriv (n : ℕ) : HasDerivAt (majF (2 * n + 1))
    ((2 * n + 1 : ℝ) * ((2 * n).choose n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n)) 0 := by
  have hfun : majF (2 * n + 1) = fun t => ∑ i ∈ Finset.range (n + 1),
      ((2 * n + 1).choose (n + 1 + i) : ℝ) * (1 / 2 + t) ^ (n + 1 + i) * (1 / 2 - t) ^ (n - i) := by
    funext t; exact E71_odd n t
  rw [hfun]
  have hsum := HasDerivAt.fun_sum (u := Finset.range (n + 1)) (x := (0 : ℝ))
    (fun i _ => E71_term ((2 * n + 1).choose (n + 1 + i) : ℝ) (n + 1 + i) (n - i) 0)
  refine hsum.congr_deriv ?_
  have hterm : ∀ i ∈ Finset.range (n + 1),
      ((2 * n + 1).choose (n + 1 + i) : ℝ) * (((n + 1 + i : ℕ) : ℝ) * (1 / 2 + 0) ^ (n + 1 + i - 1)) *
          (1 / 2 - 0) ^ (n - i) +
        ((2 * n + 1).choose (n + 1 + i) : ℝ) * (1 / 2 + 0) ^ (n + 1 + i) *
          (((n - i : ℕ) : ℝ) * (1 / 2 - 0) ^ (n - i - 1) * (-1)) =
      (2 * n + 1 : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n) *
        (((2 * n).choose (n + i) : ℝ) - ((2 * n).choose (n + (i + 1)) : ℝ)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have e1 : ((2 * n + 1).choose (n + 1 + i) : ℝ) * ((n + 1 + i : ℕ) : ℝ) =
        (2 * n + 1 : ℝ) * ((2 * n).choose (n + i) : ℝ) := by
      have := Nat.add_one_mul_choose_eq (2 * n) (n + i)
      have h : n + 1 + i = (n + i).succ := by omega
      rw [h]
      exact_mod_cast this.symm
    have e2 : ((2 * n + 1).choose (n + 1 + i) : ℝ) * ((n - i : ℕ) : ℝ) =
        (2 * n + 1 : ℝ) * ((2 * n).choose (n + (i + 1)) : ℝ) := by
      have := Nat.choose_mul_succ_eq (2 * n) (n + (i + 1))
      have h : 2 * n + 1 - (n + (i + 1)) = n - i := by omega
      rw [h] at this
      have h' : n + 1 + i = n + (i + 1) := by omega
      rw [h']
      have : ((2 * n).choose (n + (i + 1)) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) =
          ((2 * n + 1).choose (n + (i + 1)) : ℝ) * ((n - i : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    have p1 : ((1 : ℝ) / 2 + 0) ^ (n + 1 + i - 1) * (1 / 2 - 0) ^ (n - i) = (2 : ℝ)⁻¹ ^ (2 * n) := by
      rw [add_zero, sub_zero, ← pow_add]
      have : n + 1 + i - 1 + (n - i) = 2 * n := by omega
      rw [this]; norm_num
    have p2 : ((n - i : ℕ) : ℝ) * (((1 : ℝ) / 2 + 0) ^ (n + 1 + i) * (1 / 2 - 0) ^ (n - i - 1)) =
        ((n - i : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n) := by
      rcases Nat.lt_or_ge i n with h | h
      · rw [add_zero, sub_zero, ← pow_add]
        have : n + 1 + i + (n - i - 1) = 2 * n := by omega
        rw [this]; norm_num
      · have : n - i = 0 := by omega
        rw [this]; simp
    calc _ = ((2 * n + 1).choose (n + 1 + i) : ℝ) * ((n + 1 + i : ℕ) : ℝ) *
          (((1 : ℝ) / 2 + 0) ^ (n + 1 + i - 1) * (1 / 2 - 0) ^ (n - i)) -
          ((2 * n + 1).choose (n + 1 + i) : ℝ) * (((n - i : ℕ) : ℝ) *
            (((1 : ℝ) / 2 + 0) ^ (n + 1 + i) * (1 / 2 - 0) ^ (n - i - 1))) := by ring
      _ = _ := by rw [p1, p2, e1, ← mul_assoc, e2]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun i => ((2 * n).choose (n + i) : ℝ))]
  have : (2 * n).choose (n + (n + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [this]
  ring

theorem E71_part1 (J : ℕ) (hJ : Odd J) : deriv (majF J) 0 =
      (J : ℝ) * ((J - 1).choose ((J - 1) / 2) : ℝ) * (2 : ℝ)⁻¹ ^ (J - 1) := by
  obtain ⟨n, rfl⟩ := hJ
  rw [(E71_deriv n).deriv]
  have h1 : 2 * n + 1 - 1 = 2 * n := by omega
  have h2 : 2 * n / 2 = n := by omega
  rw [h1, h2]
  push_cast
  ring

theorem E71_ratio (k : ℕ) : deriv (majF (2 * k + 1)) 0 /
      Real.sqrt (2 * (2 * (k : ℝ) + 1) / Real.pi) = Real.sqrt ((Real.pi / 2) / Real.Wallis.W k) := by
  rw [(E71_deriv k).deriv]
  have hpi := Real.pi_pos
  have hk : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hC : (0 : ℝ) < ((2 * k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * k)
  have hfac : ((2 * k).factorial : ℝ) = ((2 * k).choose k : ℝ) * (k.factorial : ℝ) * (k.factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
    have h : 2 * k - k = k := by omega
    rw [h] at this
    exact_mod_cast this.symm
  have hkf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  set X : ℝ := 2 ^ (2 * k) with hX
  have hXpos : 0 < X := by positivity
  have e1 : (2 : ℝ)⁻¹ ^ (2 * k) = X⁻¹ := by rw [hX, inv_pow]
  have e2 : (2 : ℝ) ^ (4 * k) = X ^ 2 := by
    rw [hX, ← pow_mul]; congr 1; ring
  have hnn : 0 ≤ (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k) /
      Real.sqrt (2 * (2 * (k : ℝ) + 1) / Real.pi) := by positivity
  rw [← Real.sqrt_sq hnn]
  congr 1
  rw [div_pow, Real.sq_sqrt (by positivity), Real.Wallis.W_eq_factorial_ratio, hfac, e1, e2]
  field_simp

theorem E71_part2 : Filter.Tendsto (fun k : ℕ => deriv (majF (2 * k + 1)) 0 /
      Real.sqrt (2 * (2 * (k : ℝ) + 1) / Real.pi)) Filter.atTop (nhds 1) := by
  have h : (fun k : ℕ => deriv (majF (2 * k + 1)) 0 /
      Real.sqrt (2 * (2 * (k : ℝ) + 1) / Real.pi)) =
      fun k : ℕ => Real.sqrt ((Real.pi / 2) / Real.Wallis.W k) := funext E71_ratio
  rw [h]
  have hpi := Real.pi_pos
  have h1 : Filter.Tendsto (fun k : ℕ => (Real.pi / 2) / Real.Wallis.W k) Filter.atTop
      (nhds ((Real.pi / 2) / (Real.pi / 2))) :=
    tendsto_const_nhds.div Real.Wallis.tendsto_W_nhds_pi_div_two (by positivity)
  rw [div_self (by positivity)] at h1
  have := h1.sqrt
  rwa [Real.sqrt_one] at this

theorem E71_part3 : ∃ J : ℕ, Odd J ∧ 200 ≤ deriv (majF J) 0 := by
  have h1 : ∀ᶠ k : ℕ in Filter.atTop, (1 : ℝ) / 2 < deriv (majF (2 * k + 1)) 0 /
      Real.sqrt (2 * (2 * (k : ℝ) + 1) / Real.pi) :=
    E71_part2.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨k, hk1, hk2⟩ := (h1.and (Filter.eventually_ge_atTop 160000)).exists
  refine ⟨2 * k + 1, ⟨k, rfl⟩, ?_⟩
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hk' : (160000 : ℝ) ≤ k := by exact_mod_cast hk2
  have hs : (400 : ℝ) ≤ Real.sqrt (2 * (2 * (k : ℝ) + 1) / Real.pi) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hpi]
    nlinarith
  rw [lt_div_iff₀ (by positivity)] at hk1
  linarith

noncomputable def E71_f (t : ℝ) : ℝ :=
  (1 / 2 + t) * Real.log (1 + 2 * t) + (1 / 2 - t) * Real.log (1 - 2 * t)

theorem E71_K1 (t : ℝ) : klBernE (1 / 2 + t) (1 / 2) = ENNReal.ofReal (E71_f t) := by
  unfold klBernE
  rw [if_neg (by norm_num)]
  congr 1
  unfold RegretBandits.Stochastic.klBern E71_f
  have e1 : (1 / 2 + t) / (1 / 2) = 1 + 2 * t := by ring
  have e2 : (1 - (1 / 2 + t)) / (1 - 1 / 2) = 1 - 2 * t := by ring
  have e3 : 1 - (1 / 2 + t) = 1 / 2 - t := by ring
  rw [e1, e2, e3]

theorem E71_even (t : ℝ) : E71_f (-t) = E71_f t := by
  unfold E71_f
  have e1 : 1 + 2 * -t = 1 - 2 * t := by ring
  have e2 : 1 - 2 * -t = 1 + 2 * t := by ring
  have e3 : 1 / 2 + -t = 1 / 2 - t := by ring
  have e4 : 1 / 2 - -t = 1 / 2 + t := by ring
  rw [e1, e2, e3, e4]; ring

theorem E71_K1' (t : ℝ) : klBernE (1 / 2 - t) (1 / 2) = ENNReal.ofReal (E71_f t) := by
  rw [← E71_even, ← E71_K1]; congr 1

theorem E71_K2 (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1 / 2) : E71_f t ≤ 4 * t ^ 2 := by
  unfold E71_f
  have a1 : Real.log (1 + 2 * t) ≤ 2 * t := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 * t by linarith); linarith
  have a2 : Real.log (1 - 2 * t) ≤ -(2 * t) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - 2 * t by linarith); linarith
  have b1 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 1 / 2 + t by linarith)
  have b2 := mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ 1 / 2 - t by linarith)
  nlinarith

theorem E71_K3 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 16) : t ^ 2 ≤ E71_f t := by
  have hb : |2 * t| ^ 3 / (1 - |2 * t|) ≤ 10 * t ^ 3 := by
    rw [abs_of_nonneg (by linarith), div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg h0 3]
  have hb' : |-(2 * t)| ^ 3 / (1 - |-(2 * t)|) ≤ 10 * t ^ 3 := by rwa [abs_neg]
  have hA := Real.abs_log_sub_add_sum_range_le (x := 2 * t)
    (by rw [abs_of_nonneg (by linarith)]; linarith) 2
  have hB := Real.abs_log_sub_add_sum_range_le (x := -(2 * t))
    (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith) 2
  have eA : ∑ i ∈ Finset.range 2, (2 * t) ^ (i + 1) / ((i : ℝ) + 1) = 2 * t + 2 * t ^ 2 := by
    simp [Finset.sum_range_succ]; ring
  have eB : ∑ i ∈ Finset.range 2, (-(2 * t)) ^ (i + 1) / ((i : ℝ) + 1) = -(2 * t) + 2 * t ^ 2 := by
    simp [Finset.sum_range_succ]; ring
  rw [eA, abs_le] at hA
  rw [eB, abs_le, sub_neg_eq_add] at hB
  have L1 : -(2 * t) - 2 * t ^ 2 - 10 * t ^ 3 ≤ Real.log (1 - 2 * t) := by linarith [hA.1]
  have L2 : 2 * t - 2 * t ^ 2 - 10 * t ^ 3 ≤ Real.log (1 + 2 * t) := by linarith [hB.1]
  unfold E71_f
  have b1 := mul_le_mul_of_nonneg_left L2 (show (0 : ℝ) ≤ 1 / 2 + t by linarith)
  have b2 := mul_le_mul_of_nonneg_left L1 (show (0 : ℝ) ≤ 1 / 2 - t by linarith)
  have : 10 * t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  nlinarith

theorem E71_fderiv (t : ℝ) (h0 : -(1 / 2) < t) (h1 : t < 1 / 2) :
    HasDerivAt E71_f (Real.log (1 + 2 * t) - Real.log (1 - 2 * t)) t := by
  have hp : (1 : ℝ) + 2 * t ≠ 0 := by linarith
  have hq : (1 : ℝ) - 2 * t ≠ 0 := by linarith
  have d1 : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 t := by
    simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_add 1
  have d2 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) t := by
    simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_sub 1
  have d3 : HasDerivAt (fun t : ℝ => 1 / 2 + t) 1 t := by
    simpa using (hasDerivAt_id' t).const_add (1 / 2 : ℝ)
  have d4 : HasDerivAt (fun t : ℝ => 1 / 2 - t) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub (1 / 2 : ℝ)
  have := (d3.mul (d1.log hp)).add (d4.mul (d2.log hq))
  refine this.congr_deriv ?_
  field_simp
  ring

theorem E71_f_zero : E71_f 0 = 0 := by simp [E71_f]

theorem E71_f_cont : ContinuousOn E71_f (Set.Icc 0 (1 / 4)) := fun t ht =>
  (E71_fderiv t (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt

theorem E71_f_mono : StrictMonoOn E71_f (Set.Icc 0 (1 / 4)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) E71_f_cont
  intro t ht
  rw [interior_Icc] at ht
  rw [(E71_fderiv t (by linarith [ht.1]) (by linarith [ht.2])).deriv, sub_pos]
  exact Real.log_lt_log (by linarith [ht.2]) (by linarith [ht.1])

theorem E71_part4 (J : ℕ) (hJ : Odd J) (hJ' : 200 ≤ deriv (majF J) 0) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
        ∃ h tG tH : ℝ, AmpData J ε h tG tH ∧
          ∀ h' : ℝ, 0 < h' → h' < 1 / 4 →
            klBernE (1 / 2 + h') (1 / 2) = ENNReal.ofReal ε → h' = h := by
  obtain ⟨n, rfl⟩ := hJ
  have hd : HasDerivAt (majF (2 * n + 1)) (deriv (majF (2 * n + 1)) 0) 0 :=
    (E71_deriv n).differentiableAt.hasDerivAt
  set F' := deriv (majF (2 * n + 1)) 0 with hF'
  have hbound := hd.isLittleO.bound (show (0 : ℝ) < 10 by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hbound
  have hz := E71_zero n
  have hlow : ∀ t : ℝ, 0 ≤ t → t < δ → 1 / 2 + 190 * t ≤ majF (2 * n + 1) t := by
    intro t ht0 ht1
    have := hball (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]; exact ht1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht0, smul_eq_mul, hz,
      abs_le] at this
    nlinarith [this.1]
  have hcont : Continuous (majF (2 * n + 1)) := by
    unfold majF; fun_prop
  set δ' := min (δ / 2) (1 / 4) with hδ'
  have hδ'pos : 0 < δ' := lt_min (by linarith) (by norm_num)
  have hδ'1 : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ'2 : δ' ≤ 1 / 4 := min_le_right _ _
  have hIVT : ∀ c : ℝ, 0 < c → c ≤ 190 * δ' →
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 4 ∧ majF (2 * n + 1) t = 1 / 2 + c ∧ 190 * t ≤ c := by
    intro c hc0 hc1
    have hmem : 1 / 2 + c ∈ Set.Icc (majF (2 * n + 1) 0) (majF (2 * n + 1) δ') := by
      refine ⟨by rw [hz]; linarith, ?_⟩
      have := hlow δ' hδ'pos.le hδ'1
      linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hδ'pos.le hcont.continuousOn hmem
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [hz] at hft; linarith
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have := hlow t ht.1 (lt_of_le_of_lt ht.2 hδ'1)
    exact ⟨t, htpos, ht.2.trans hδ'2, hft, by linarith⟩
  refine ⟨min (1 / 256) ((190 * δ' / 8) ^ 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro ε hε hε1
  have hεa : ε ≤ 1 / 256 := hε1.trans (min_le_left _ _)
  have hεb : ε ≤ (190 * δ' / 8) ^ 2 := hε1.trans (min_le_right _ _)
  set s := Real.sqrt ε with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hε
  have hss : s ^ 2 = ε := Real.sq_sqrt hε.le
  have hsle : s ≤ 190 * δ' / 8 := (Real.sqrt_le_left (by positivity)).mpr hεb
  -- h
  have hmemf : ε ∈ Set.Icc (E71_f 0) (E71_f (1 / 16)) := by
    refine ⟨by rw [E71_f_zero]; exact hε.le, ?_⟩
    have := E71_K3 (1 / 16) (by norm_num) le_rfl
    norm_num at this
    linarith
  obtain ⟨h, hh, hfh⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (E71_f_cont.mono (Set.Icc_subset_Icc le_rfl (by norm_num))) hmemf
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [E71_f_zero] at hfh; linarith
  have hhpos : 0 < h := lt_of_le_of_ne hh.1 (Ne.symm hh0)
  have hhsq : h ^ 2 ≤ ε := by rw [← hfh]; exact E71_K3 h hh.1 hh.2
  have hhs : h ≤ s := by
    rw [hs]; exact (Real.le_sqrt' hhpos).mpr hhsq
  obtain ⟨tG, hG0, hG1, hGF, hGle⟩ := hIVT (8 * s) (by positivity) (by linarith)
  obtain ⟨tH, hH0, hH1, hHF, hHle⟩ := hIVT h hhpos (by linarith)
  have hfG : E71_f tG ≤ ε / 100 := by
    have h1 := E71_K2 tG hG0.le (by linarith)
    have h2 : (190 * tG) ^ 2 ≤ (8 * s) ^ 2 := pow_le_pow_left₀ (by positivity) hGle 2
    nlinarith
  have hfH : E71_f tH ≤ ε / 100 := by
    have h1 := E71_K2 tH hH0.le (by linarith)
    have h2 : (190 * tH) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) (hHle.trans hhs) 2
    nlinarith
  refine ⟨h, tG, tH, ⟨hhpos, by linarith [hh.2], ?_, hG0, by linarith, hH0, by linarith, hGF, hHF,
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [E71_K1, hfh]
  · rw [E71_K1]; exact ENNReal.ofReal_le_ofReal hfG
  · rw [E71_K1']; exact ENNReal.ofReal_le_ofReal hfG
  · rw [E71_K1]; exact ENNReal.ofReal_le_ofReal hfH
  · rw [E71_K1']; exact ENNReal.ofReal_le_ofReal hfH
  · intro h' h'0 h'1 hkl
    rw [E71_K1] at hkl
    have hm' : h' ∈ Set.Icc (0 : ℝ) (1 / 4) := ⟨h'0.le, h'1.le⟩
    have hm : h ∈ Set.Icc (0 : ℝ) (1 / 4) := ⟨hh.1, by linarith [hh.2]⟩
    have hpos' : 0 < E71_f h' := by
      have := E71_f_mono (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 4)) hm' h'0
      rwa [E71_f_zero] at this
    have heq : E71_f h' = ε := (ENNReal.ofReal_eq_ofReal_iff hpos'.le hε.le).mp hkl
    exact E71_f_mono.injOn hm' hm (heq.trans hfh.symm)

theorem solution :
    (∀ J : ℕ, Odd J → deriv (majF J) 0 =
      (J : ℝ) * ((J - 1).choose ((J - 1) / 2) : ℝ) * (2 : ℝ)⁻¹ ^ (J - 1)) ∧
    Filter.Tendsto (fun k : ℕ => deriv (majF (2 * k + 1)) 0 /
      Real.sqrt (2 * (2 * (k : ℝ) + 1) / Real.pi)) Filter.atTop (nhds 1) ∧
    (∃ J : ℕ, Odd J ∧ 200 ≤ deriv (majF J) 0) ∧
    ∀ J : ℕ, Odd J → 200 ≤ deriv (majF J) 0 →
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
        ∃ h tG tH : ℝ, AmpData J ε h tG tH ∧
          ∀ h' : ℝ, 0 < h' → h' < 1 / 4 →
            klBernE (1 / 2 + h') (1 / 2) = ENNReal.ofReal ε → h' = h :=
  ⟨E71_part1, E71_part2, E71_part3, E71_part4⟩
