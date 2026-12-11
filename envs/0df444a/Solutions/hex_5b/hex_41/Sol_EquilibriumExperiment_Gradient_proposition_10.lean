-- Prove2me | solution 1 for EquilibriumExperiment.Gradient.proposition_10
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T14:15:32.892488+00:00
-- url     : https://prove2.me/submissions/10344537-5374-4291-9dcd-c70c23443396

import Mathlib
import Definitions.hex_bd.hex_0b.Def_EquilibriumExperiment_Gradient_Model

open MeasureTheory ProbabilityTheory Filter Topology

namespace EquilibriumExperiment.Gradient

private noncomputable def weight (n k : ℕ) (p : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ n k).eval p

private theorem weight_eq (n k : ℕ) (p : ℝ) :
    weight n k p = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  simp [weight, bernsteinPolynomial]

private theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    0 ≤ weight n k p := by
  rw [weight_eq]
  have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

private theorem weight_sum (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), weight n k p = 1 := by
  simpa [weight, Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval p) (bernsteinPolynomial.sum ℝ n)

private theorem weight_variance (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((n : ℝ) * p - k) ^ 2 * weight n k p =
      n * p * (1 - p) := by
  simpa [weight, Polynomial.eval_finsetSum, nsmul_eq_mul] using
    congrArg (Polynomial.eval p) (bernsteinPolynomial.variance ℝ n)

-- Bernstein differentiation expresses the derivative as an average of forward differences.
private theorem weighted_deriv (a : ℕ → ℝ) (n : ℕ) (p : ℝ) :
    HasDerivAt (fun m => ∑ k ∈ Finset.range (n + 2), weight (n + 1) k m * a k)
      ((n + 1 : ℝ) * ∑ k ∈ Finset.range (n + 1), weight n k p * (a (k + 1) - a k)) p := by
  have h := HasDerivAt.fun_sum (u := Finset.range (n + 2))
    (fun k _ => ((bernsteinPolynomial ℝ (n + 1) k).hasDerivAt p).mul_const (a k))
  change HasDerivAt (fun m => ∑ k ∈ Finset.range (n + 2), weight (n + 1) k m * a k) _ p at h
  convert h using 1
  conv_rhs => rw [Finset.sum_range_succ']
  rw [bernsteinPolynomial.derivative_zero]
  simp only [bernsteinPolynomial.derivative_succ_aux, Nat.cast_succ, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_natCast,
    Polynomial.eval_one, Nat.add_sub_cancel]
  change _ = (∑ k ∈ Finset.range (n + 1),
    ((n + 1 : ℝ) * (weight n k p - weight n (k + 1) p)) * a (k + 1)) +
      (-(n + 1 : ℝ)) * weight n 0 p * a 0
  have htail : weight n (n + 1) p = 0 := by
    rw [weight, bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self n), Polynomial.eval_zero]
  have hshift : (∑ k ∈ Finset.range (n + 1), weight n (k + 1) p * a (k + 1)) +
      weight n 0 p * a 0 = ∑ k ∈ Finset.range (n + 1), weight n k p * a k := by
    rw [← Finset.sum_range_succ' (fun k => weight n k p * a k) (n + 1)]
    rw [Finset.sum_range_succ, htail, zero_mul, add_zero]
  have hdist : ∀ k, ((n + 1 : ℝ) * (weight n k p - weight n (k + 1) p)) * a (k + 1) =
      (n + 1 : ℝ) * (weight n k p * a (k + 1) - weight n (k + 1) p * a (k + 1)) := by
    intro k
    ring
  conv_rhs => rw [Finset.sum_congr rfl (fun k _ => hdist k), ← Finset.mul_sum]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← hshift]
  ring

private theorem demand_ae_nonneg {B : Type} [MeasurableSpace B] (M : Market B)
    (hM : M.Standing) (n : ℕ) : ∀ᵐ D ∂M.F n, 0 ≤ D := by
  rw [ae_iff]
  convert (hM.2.1 n).2 using 2
  ext D
  simp [not_le]

private theorem allocation_bound {B : Type} [MeasurableSpace B] (M : Market B)
    (hM : M.Standing) {C : ℝ} (hC : ∀ d t, 0 ≤ d → 0 ≤ t → 0 ≤ M.l d t ∧ M.l d t ≤ C)
    {D t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t) : M.Ω D t ∈ Set.Icc (0 : ℝ) (1 + C) := by
  have hω := hM.2.2.2.2.2.2.1.1 _ (div_nonneg hD ht)
  rw [hM.2.2.2.2.2.2.2.2.2.2.2.1 D t hD ht]
  exact ⟨add_nonneg hω.1 (hC D t hD ht).1, add_le_add hω.2 (hC D t hD ht).2⟩

private theorem allocation_integrable {B : Type} [MeasurableSpace B] (M : Market B)
    (hM : M.Standing) (n k : ℕ) : Integrable (fun D => M.Ω D k) (M.F n) := by
  have : IsProbabilityMeasure (M.F n) := (hM.2.1 n).1
  obtain ⟨C, hC⟩ := hM.2.2.2.2.2.2.2.2.2.1
  apply Integrable.of_bound (hM.2.2.2.2.2.2.2.2.2.2.2.2.1 k).aestronglyMeasurable (1 + C)
  filter_upwards [demand_ae_nonneg M hM n] with D hD
  have hb := allocation_bound M hM hC hD (Nat.cast_nonneg (α := ℝ) k)
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

private theorem q_deriv_nonpos {B : Type} [MeasurableSpace B] (M : Market B) (hM : M.Standing)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) : deriv (M.q n) p ≤ 0 := by
  have hD := demand_ae_nonneg M hM n
  have hInt := allocation_integrable M hM n
  cases n with
  | zero =>
    have hq : M.q 0 = fun _ => ∫ D, M.Ω D 0 ∂(M.F 0) := by
      funext x
      norm_num [Market.q]
    simp [hq]
  | succ n =>
    have h := weighted_deriv (fun k => ∫ D, M.Ω D k ∂(M.F (n + 1))) n p
    simp only [weight_eq] at h
    have he := h.deriv
    change deriv (M.q (n + 1)) p = _ at he
    rw [he]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply Finset.sum_nonpos
    intro k _
    rw [← weight_eq]
    apply mul_nonpos_of_nonneg_of_nonpos (weight_nonneg hp hp1 n k)
    apply sub_nonpos.mpr
    apply integral_mono_ae (hInt (k + 1)) (hInt k)
    filter_upwards [hD] with D hD
    exact hM.2.2.2.2.2.2.2.2.1 D k (k + 1 : ℕ) hD (by positivity)
      (by exact_mod_cast Nat.le_succ k)


private theorem power_deriv (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => x ^ k) ((k : ℝ) * x ^ k / x) x := by
  have he : (k : ℝ) * x ^ k / x = (k : ℝ) * x ^ (k - 1) := by
    cases k with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hx]
  rw [he]
  exact hasDerivAt_pow k x

-- The score identity controls the derivative of a uniformly small coefficient error.
private theorem weight_score {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {n k : ℕ} (hk : k ≤ n) :
    HasDerivAt (weight n k) (weight n k p * ((k : ℝ) - (n : ℝ) * p) / (p * (1 - p))) p := by
  have hc : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
  have h := ((power_deriv k hp.ne').const_mul (n.choose k : ℝ)).mul
    ((power_deriv (n - k) (sub_ne_zero.mpr hp1.ne')).comp p hc)
  simp only [Function.comp_def] at h
  have he : (n.choose k : ℝ) * ((k : ℝ) * p ^ k / p) * (1 - p) ^ (n - k) +
      ((n.choose k : ℝ) * p ^ k) * (((n - k : ℕ) : ℝ) * (1 - p) ^ (n - k) / (1 - p) * -1) =
      weight n k p * ((k : ℝ) - (n : ℝ) * p) / (p * (1 - p)) := by
    rw [weight_eq, Nat.cast_sub hk]
    field_simp [hp.ne', sub_ne_zero.mpr hp1.ne']
    ring
  rw [← he]
  have hw : weight n k = fun x => (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) :=
    funext (weight_eq n k)
  rw [hw]
  exact h

private theorem weighted_score (a : ℕ → ℝ) (n : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun m => ∑ k ∈ Finset.range (n + 1), weight n k m * a k)
      (∑ k ∈ Finset.range (n + 1), weight n k p * ((k : ℝ) - (n : ℝ) * p) /
        (p * (1 - p)) * a k) p := by
  apply HasDerivAt.fun_sum
  intro k hk
  exact (weight_score hp hp1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mul_const _

-- Apply the binomial generating function at 1/2 to bound the low-supply tail.
private theorem lower_tail {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (n : ℝ) * p / 4), weight n k p
      ≤ Real.exp (-(n : ℝ) * p / 4) := by
  have hGF : ∑ k ∈ Finset.range (n + 1), weight n k p * (1 / 2 : ℝ) ^ k = (1 - p / 2) ^ n := by
    rw [show 1 - p / 2 = p * (1 / 2) + (1 - p) by ring, add_pow]
    apply Finset.sum_congr rfl
    intro k _
    rw [weight_eq, mul_pow]
    ring
  have hpow (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
    rw [← mul_one (k : ℝ), Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    norm_num at *
    linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (n : ℝ) * p / 4),
        Real.exp ((n : ℝ) * p / 4) * (weight n k p * (1 / 2 : ℝ) ^ k) := by
        apply Finset.sum_le_sum
        intro k hk
        have h := (Finset.mem_filter.mp hk).2
        have hx := (hpow k).trans (Real.exp_le_exp.mpr h)
        calc
          weight n k p = (2 : ℝ) ^ k * (weight n k p * (1 / 2 : ℝ) ^ k) := by
            rw [mul_left_comm, ← mul_pow]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right hx
            (mul_nonneg (weight_nonneg hp hp1 n k) (by positivity))
    _ ≤ ∑ k ∈ Finset.range (n + 1), Real.exp ((n : ℝ) * p / 4) *
        (weight n k p * (1 / 2 : ℝ) ^ k) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro k _ _
        exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (weight_nonneg hp hp1 n k) (by positivity))
    _ = Real.exp ((n : ℝ) * p / 4) * (1 - p / 2) ^ n := by rw [← Finset.mul_sum, hGF]
    _ ≤ Real.exp ((n : ℝ) * p / 4) * Real.exp (-(n : ℝ) * (p / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      rw [show -(n : ℝ) * (p / 2) = n * (-(p / 2)) by ring, Real.exp_nat_mul]
      apply pow_le_pow_left₀ (by linarith)
      linarith [Real.add_one_le_exp (-(p / 2))]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring


private theorem weight_abs_dev {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), weight n k p * |(k : ℝ) - (n : ℝ) * p| ≤
      Real.sqrt (n : ℝ) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
    (fun k => Real.sqrt (weight n k p))
    (fun k => |(k : ℝ) - (n : ℝ) * p| * Real.sqrt (weight n k p))
  have hprod (k : ℕ) : Real.sqrt (weight n k p) *
      (|(k : ℝ) - (n : ℝ) * p| * Real.sqrt (weight n k p)) =
      weight n k p * |(k : ℝ) - (n : ℝ) * p| := by
    rw [mul_left_comm, ← pow_two, Real.sq_sqrt (weight_nonneg hp hp1 n k), mul_comm]
  have hsq (k : ℕ) : (|(k : ℝ) - (n : ℝ) * p| * Real.sqrt (weight n k p)) ^ 2 =
      ((n : ℝ) * p - k) ^ 2 * weight n k p := by
    rw [mul_pow, sq_abs, Real.sq_sqrt (weight_nonneg hp hp1 n k)]
    ring
  simp only [hprod, hsq, Real.sq_sqrt (weight_nonneg hp hp1 n _), weight_sum,
    weight_variance, one_mul] at h
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hn : 0 ≤ (n : ℝ) := by positivity
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hp1 hn, mul_nonneg (mul_nonneg hn hp) hp])

private theorem exp_tail_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ) * c)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    ((tendsto_mul_const_atTop_of_pos hc).2 tendsto_natCast_atTop_atTop)).div_const c
  rw [zero_div] at h
  convert h using 1
  ext n
  dsimp
  rw [pow_one, neg_mul, mul_comm (n : ℝ) c]
  field_simp


private noncomputable def binomialSlope (n : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  (n + 1 : ℝ) * ∑ k ∈ Finset.range (n + 1), weight n k p * (f (k + 1) - f k)

private theorem binomialSlope_sub (n : ℕ) (p : ℝ) (f g : ℕ → ℝ) :
    binomialSlope n p f - binomialSlope n p g = binomialSlope n p (fun k => f k - g k) := by
  unfold binomialSlope
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem slope_error_bound {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {e : ℕ → ℝ}
    (n : ℕ) {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (he : ∀ k ≤ n + 1, |e k| ≤ C)
    (hgood : ∀ k ≤ n + 1, (n + 1 : ℝ) * p / 4 < k → |e k| ≤ a) :
    |binomialSlope n p e| ≤ (a * Real.sqrt (n + 1) +
      C * ((n + 1 : ℝ) * Real.exp (-(n + 1 : ℝ) * p / 4))) / (p * (1 - p)) := by
  classical
  let N : ℕ := n + 1
  let c : ℝ := p * (1 - p)
  have hc : 0 < c := mul_pos hp (sub_pos.mpr hp1)
  let low := fun k : ℕ => (k : ℝ) ≤ (N : ℝ) * p / 4
  have hs := ((weighted_deriv e n p).deriv.symm.trans (weighted_score e N hp hp1).deriv)
  change binomialSlope n p e = _ at hs
  have hf : (∑ k ∈ Finset.range (N + 1), weight N k p * ((k : ℝ) - (N : ℝ) * p) / c * e k) =
      (∑ k ∈ Finset.range (N + 1), weight N k p * ((k : ℝ) - (N : ℝ) * p) * e k) / c := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hf] at hs
  rw [hs, abs_div, abs_of_pos hc]
  apply (div_le_div_iff_of_pos_right hc).2
  calc
    _ ≤ ∑ k ∈ Finset.range (N + 1), |weight N k p * ((k : ℝ) - (N : ℝ) * p) * e k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (N + 1),
        (a * (weight N k p * |(k : ℝ) - (N : ℝ) * p|) +
          if low k then (C * (N : ℝ)) * weight N k p else 0) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hw := weight_nonneg hp.le hp1.le N k
      rw [abs_mul, abs_mul, abs_of_nonneg hw]
      by_cases h : low k
      · rw [if_pos h]
        have hk0 : 0 ≤ (k : ℝ) := by positivity
        have hk1 : (k : ℝ) ≤ N := by exact_mod_cast hkN
        have hpN : 0 ≤ (N : ℝ) * p := by positivity
        have hpN' : (N : ℝ) * p ≤ N := mul_le_of_le_one_right (by positivity) hp1.le
        have habs : |(k : ℝ) - (N : ℝ) * p| ≤ N := abs_le.mpr ⟨by linarith, by linarith⟩
        have hbound := mul_le_mul (mul_le_mul_of_nonneg_left habs hw) (he k hkN)
          (abs_nonneg _) (by positivity : 0 ≤ weight N k p * (N : ℝ))
        calc
          _ ≤ (C * (N : ℝ)) * weight N k p := hbound.trans_eq (by ring)
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
      · rw [if_neg h, add_zero]
        have hk' : (N : ℝ) * p / 4 < k := lt_of_not_ge h
        calc
          _ ≤ (weight N k p * |(k : ℝ) - (N : ℝ) * p|) * a :=
            mul_le_mul_of_nonneg_left (hgood k hkN (by simpa [N] using hk')) (by positivity)
          _ = _ := mul_comm _ _
    _ = a * (∑ k ∈ Finset.range (N + 1), weight N k p * |(k : ℝ) - (N : ℝ) * p|) +
        (C * (N : ℝ)) * ∑ k ∈ (Finset.range (N + 1)).filter low, weight N k p := by
      simp only [Finset.sum_add_distrib, Finset.sum_filter, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      split <;> simp_all
    _ ≤ _ := by
      simpa only [N, low, Nat.cast_succ, mul_assoc] using
        add_le_add (mul_le_mul_of_nonneg_left (weight_abs_dev hp.le hp1.le N) ha)
          (mul_le_mul_of_nonneg_left (lower_tail hp.le hp1.le N)
            (mul_nonneg hC (Nat.cast_nonneg N)))


private noncomputable def slopeFun (ω : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  -deriv ω (x.1 / x.2) * (x.1 / x.2 ^ 2)

private theorem hasDerivAt_ratio {ω : ℝ → ℝ} (hω : IsRegularAllocation ω)
    {D p : ℝ} (hD : 0 < D) (hp : 0 < p) :
    HasDerivAt (fun x : ℝ => ω (D / x)) (slopeFun ω (D,p)) p := by
  have h : DifferentiableAt ℝ ω (D / p) :=
    (hω.2.1.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds (div_pos hD hp))
  have hd : HasDerivAt (fun x : ℝ => D / x) (-D / p ^ 2) p := by
    simpa only [id_eq, zero_mul, mul_one, zero_sub] using
      (hasDerivAt_const p D).fun_div (hasDerivAt_id p) hp.ne'
  unfold slopeFun
  rw [neg_mul, ← mul_neg, ← neg_div]
  exact h.hasDerivAt.comp p hd

private theorem continuousOn_slopeFun {ω : ℝ → ℝ} (hω : IsRegularAllocation ω) :
    ContinuousOn (slopeFun ω) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hx : ∀ x : ℝ × ℝ, x ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 → 0 < x.2 := fun _ h => h.2
  have hd : ContinuousOn (fun x : ℝ × ℝ => x.1 / x.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    continuous_fst.continuousOn.div continuous_snd.continuousOn (fun x h => (hx x h).ne')
  have hdr := (hω.2.1.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)).comp hd
    (fun _ h => Set.mem_Ioi.mpr (div_pos (Set.mem_Ioi.mp h.1) (Set.mem_Ioi.mp h.2)))
  exact hdr.neg.mul (continuous_fst.continuousOn.div (continuous_snd.continuousOn.pow 2)
    (fun x h => pow_ne_zero 2 (hx x h).ne'))

private theorem smooth_increment {ω : ℝ → ℝ} (hω : IsRegularAllocation ω) {D : ℝ} (hD : 0 < D)
    (n k : ℕ) (hk : 0 < k) :
    ∃ s ∈ Set.Ioo ((k : ℝ) / (n + 1)) ((k + 1 : ℝ) / (n + 1)),
      (n + 1 : ℝ) * (ω (D / ((k + 1 : ℝ) / (n + 1))) - ω (D / ((k : ℝ) / (n + 1)))) =
        slopeFun ω (D,s) := by
  let a : ℝ := k / (n + 1 : ℝ)
  let b : ℝ := (k + 1 : ℝ) / (n + 1)
  have ha : 0 < a := div_pos (by exact_mod_cast hk) (by positivity)
  have hab : a < b := by dsimp [a, b]; gcongr; linarith
  have hc : ContinuousOn (fun x : ℝ => ω (D / x)) (Set.Icc a b) :=
    fun _ hx => (hasDerivAt_ratio hω hD (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ (fun x : ℝ => ω (D / x)) (Set.Ioo a b) :=
    fun _ hx => (hasDerivAt_ratio hω hD (ha.trans hx.1)).differentiableAt.differentiableWithinAt
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope (fun x : ℝ => ω (D / x)) hab hc hd
  rw [(hasDerivAt_ratio hω hD (ha.trans hs.1)).deriv] at he
  have hstep : b - a = 1 / (n + 1 : ℝ) := by dsimp [a,b]; ring
  refine ⟨s, hs, ?_⟩
  rw [hstep] at he
  change (n + 1 : ℝ) * (ω (D / b) - ω (D / a)) = _
  rw [he]
  simp [div_eq_mul_inv, mul_comm]


private theorem root_ratio {N a x : ℝ} (hN : 0 < N) (ha : 0 < a) (hx : N * a ≤ x) :
    1 / Real.sqrt x ≤ (1 / Real.sqrt a) / Real.sqrt N := by
  calc
    _ ≤ 1 / Real.sqrt (N * a) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.2 (mul_pos hN ha)) (Real.sqrt_le_sqrt hx)
    _ = _ := by rw [Real.sqrt_mul hN.le, div_div, mul_comm]

private theorem error_slope_small {B : Type} [MeasurableSpace B] (M : Market B)
    (hM : M.Standing) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℝ, (n + 1 : ℝ) * (M.d / 2) ≤ D →
      |binomialSlope n p (fun k => M.l D k)| < ε := by
  obtain ⟨C, hC⟩ := hM.2.2.2.2.2.2.2.2.2.1
  have hC0 := (hC 0 0 le_rfl le_rfl).1.trans (hC 0 0 le_rfl le_rfl).2
  let R : ℝ := 1 / Real.sqrt (p / 4) + 1 / Real.sqrt (M.d / 2)
  have hR : 0 < R := by dsimp [R]; positivity [hM.1]
  let c : ℝ := p * (1 - p)
  have hc : 0 < c := mul_pos hp (sub_pos.mpr hp1)
  let η : ℝ := ε * c / (2 * R)
  have hη : 0 < η := by positivity
  obtain ⟨K, hK⟩ := hM.2.2.2.2.2.2.2.2.2.2.1 η hη
  have hscale (a : ℝ) (ha : 0 < a) : Tendsto (fun n : ℕ => (n + 1 : ℝ) * a) atTop atTop := by
    have h := (tendsto_mul_const_atTop_of_pos ha).2
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h.comp (tendsto_add_atTop_nat 1)
  have ht := (exp_tail_limit (c := p / 4) (by positivity)).const_mul C
  have ht' : Tendsto (fun n : ℕ => C * ((n + 1 : ℝ) * Real.exp (-(n + 1 : ℝ) * p / 4))) atTop (𝓝 0) := by
    rw [mul_zero] at ht
    refine (ht.comp (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
    dsimp
    push_cast
    rw [show -(n + 1 : ℝ) * (p / 4) = -(n + 1 : ℝ) * p / 4 by ring]
  filter_upwards [(hscale (p / 4) (by positivity)).eventually_ge_atTop K,
    (hscale (M.d / 2) (by positivity [hM.1])).eventually_ge_atTop K,
    ht'.eventually_lt_const (show 0 < ε * c / 2 by positivity)] with n hn₁ hn₂ hn₃ D hD
  have hN : 0 < (n + 1 : ℝ) := by positivity
  have hD0 : 0 ≤ D := (mul_nonneg hN.le (by positivity [hM.1])).trans hD
  have hl (k : ℕ) : |M.l D k| ≤ C := by
    obtain ⟨h₁, h₂⟩ := hC D k hD0 (Nat.cast_nonneg k)
    simpa [abs_of_nonneg h₁] using h₂
  have hgood : ∀ k : ℕ, (n + 1 : ℝ) * p / 4 < k →
      |M.l D k| ≤ (η * R) / Real.sqrt (n + 1) := by
    intro k hk
    have hk' : (n + 1 : ℝ) * (p / 4) ≤ k := by linarith
    refine (hK D k (hn₂.trans hD) (hn₁.trans hk')).trans ?_
    rw [mul_div_assoc]
    dsimp only [R]
    rw [add_div]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (root_ratio hN (by positivity) hk') (root_ratio hN (by positivity [hM.1]) hD)) hη.le
  have hh := slope_error_bound hp hp1 n (by positivity : 0 ≤ η * R / Real.sqrt (n + 1)) hC0
    (fun k _ => hl k) (fun k _ hk => hgood k hk)
  rw [div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hN)] at hh
  have heq : η * R = ε * c / 2 := by dsimp [η]; field_simp
  rw [heq] at hh
  refine hh.trans_lt ((div_lt_iff₀ hc).2 ?_)
  linarith


private theorem average_bound {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (u : ℕ → ℝ) (L a A B : ℝ) (hB : 0 ≤ B)
    (h : ∀ k ≤ n, |u k - L| ≤ a + A * ((n : ℝ) * p - k) ^ 2 +
      if (k : ℝ) ≤ (n : ℝ) * p / 4 then B else 0) :
    |(∑ k ∈ Finset.range (n + 1), weight n k p * u k) - L| ≤
      a + A * (n * p * (1 - p)) + B * Real.exp (-(n : ℝ) * p / 4) := by
  have hl : (∑ k ∈ Finset.range (n + 1), weight n k p * u k) - L =
      ∑ k ∈ Finset.range (n + 1), weight n k p * (u k - L) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, weight_sum, one_mul]
  rw [hl]
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), |weight n k p * (u k - L)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), (a * weight n k p +
        A * (((n : ℝ) * p - k) ^ 2 * weight n k p) +
        if (k : ℝ) ≤ (n : ℝ) * p / 4 then B * weight n k p else 0) := by
      apply Finset.sum_le_sum
      intro k hk
      have hw := weight_nonneg hp hp1 n k
      rw [abs_mul, abs_of_nonneg hw]
      have hh := mul_le_mul_of_nonneg_left (h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hw
      split_ifs at hh ⊢ <;> nlinarith only [hh]
    _ = a + A * (n * p * (1 - p)) +
        B * ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (n : ℝ) * p / 4),
          weight n k p := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        weight_sum, weight_variance, mul_one, Finset.sum_filter, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      split <;> simp_all
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (lower_tail hp hp1 n) hB) _

private theorem abs_diff_grid {p s : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {n k : ℕ}
    (hs : s ∈ Set.Ioo ((k : ℝ) / (n + 1)) ((k + 1 : ℝ) / (n + 1))) :
    |s - p| ≤ (|(n : ℝ) * p - k| + 1) / (n + 1 : ℝ) := by
  have hN : 0 < (n + 1 : ℝ) := by positivity
  obtain ⟨hlo, hhi⟩ := hs
  have hlo := (div_lt_iff₀ hN).1 hlo
  have hhi := (lt_div_iff₀ hN).1 hhi
  apply (le_div_iff₀ hN).2
  rw [← abs_of_nonneg hN.le, ← abs_mul, abs_le]
  constructor <;> nlinarith [le_abs_self ((n : ℝ) * p - k), neg_abs_le ((n : ℝ) * p - k)]

private theorem compact_slope_bound {ω : ℝ → ℝ} (hω : IsRegularAllocation ω)
    {d p : ℝ} (hd : 0 < d) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (d / 2) (2 * d), ∀ s ∈ Set.Icc (p / 8) 1,
      |slopeFun ω (x, s)| ≤ C := by
  let K := Set.Icc (d / 2) (2 * d) ×ˢ Set.Icc (p / 8) 1
  have hK : K ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 := by
    intro x hx
    exact ⟨lt_of_lt_of_le (by positivity) hx.1.1, lt_of_lt_of_le (by positivity) hx.2.1⟩
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hk.bddAbove_image (((continuousOn_slopeFun hω).mono hK).abs)
  exact ⟨max C 0, le_max_right _ _, fun x hx s hs =>
    (hC (Set.mem_image_of_mem _ (show (x,s) ∈ K from ⟨hx,hs⟩))).trans (le_max_left _ _)⟩


-- Use the mean value theorem away from zero supply and the exponential bound near zero.
private theorem smooth_slope_uniform {ω : ℝ → ℝ} (hω : IsRegularAllocation ω)
    {d p : ℝ} (hd : 0 < d) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ C > 0, ∀ ε > 0, ∃ δ > 0, ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ Set.Icc (d / 2) (2 * d),
        |binomialSlope n p (fun k => ω (x / ((k : ℝ) / (n + 1)))) - slopeFun ω (d,p)| ≤ C ∧
        (|x - d| < δ →
          |binomialSlope n p (fun k => ω (x / ((k : ℝ) / (n + 1)))) - slopeFun ω (d,p)| < ε) := by
  obtain ⟨C, hC0, hC⟩ := compact_slope_bound hω hd hp
  let L := slopeFun ω (d,p)
  have hL : |L| ≤ C := hC d ⟨by linarith, by linarith⟩ p ⟨by linarith, hp1⟩
  refine ⟨2 * C + 1, by positivity, ?_⟩
  intro ε hε
  have hc : ContinuousAt (slopeFun ω) (d,p) :=
    ((continuousOn_slopeFun hω) (x := (d,p)) ⟨hd,hp⟩).continuousAt
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hd,hp⟩)
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.mp hc (ε / 3) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  let E : ℕ → ℝ := fun n => (1 + C) * ((n + 1 : ℝ) * Real.exp (-(n : ℝ) * p / 4))
  have hEt : Tendsto E atTop (𝓝 0) := by
    have he : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) * (p / 4))) atTop (𝓝 0) := by
      have hadd := (tendsto_mul_const_atTop_of_pos (show 0 < p / 4 by positivity)).2
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [Function.comp_def, neg_mul] using
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hadd)
    have h := ((exp_tail_limit (c := p / 4) (by positivity)).add he).const_mul (1 + C)
    rw [add_zero, mul_zero] at h
    refine h.congr (fun n => ?_)
    dsimp [E]
    rw [show -(n : ℝ) * p / 4 = -(n : ℝ) * (p / 4) by ring]
    ring
  let V : ℕ → ℝ := fun n => (2 * C / (δ / 2) ^ 2) * (1 / (n + 1 : ℝ))
  have hV : Tendsto V atTop (𝓝 0) := by
    simpa [V] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (2 * C / (δ / 2) ^ 2)
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), hNat.eventually_gt_atTop (2 / δ),
    hEt.eventually_lt_const zero_lt_one, hEt.eventually_lt_const (show 0 < ε / 3 by positivity),
    hV.eventually_lt_const (show 0 < ε / 3 by positivity)] with n hn hnδ hE hE' hV' x hx
  let N : ℝ := n + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hNδ : 1 < δ / 2 * N := by
    have hh := (div_lt_iff₀ hδ).1 hnδ
    dsimp [N]
    nlinarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  let g : ℕ → ℝ := fun k => ω (x / ((k : ℝ) / (n + 1)))
  let u : ℕ → ℝ := fun k => N * (g (k + 1) - g k)
  have hsum : binomialSlope n p g = ∑ k ∈ Finset.range (n + 1), weight n k p * u k := by
    unfold binomialSlope
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [u, N]
    ring
  have hall (k : ℕ) : |u k - L| ≤ (1 + C) * N := by
    have hb (j : ℕ) : g j ∈ Set.Icc (0 : ℝ) 1 := by
      apply hω.1
      positivity
    have hab : |g (k + 1) - g k| ≤ 1 := abs_le.2
      ⟨by linarith [(hb (k + 1)).1, (hb k).2], by linarith [(hb (k + 1)).2, (hb k).1]⟩
    have hu : |u k| ≤ N := by
      dsimp only [u]
      rw [abs_mul, abs_of_pos hN]
      simpa using (mul_le_mul_of_nonneg_left hab hN.le)
    have hN1 : 1 ≤ N := by dsimp [N]; linarith
    exact (abs_sub _ _).trans (by nlinarith [mul_nonneg hC0 (sub_nonneg.mpr hN1)])
  have hgood (k : ℕ) (hk : k ≤ n) (hk' : (n : ℝ) * p / 4 < k) :
      ∃ s ∈ Set.Ioo ((k : ℝ) / N) ((k + 1 : ℝ) / N),
        s ∈ Set.Icc (p / 8) 1 ∧ u k = slopeFun ω (x,s) := by
    have hk0 : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk'
    obtain ⟨s, hs, he⟩ := smooth_increment hω hx0 n k (by exact_mod_cast hk0)
    have hlo : p / 8 ≤ (k : ℝ) / N := by
      apply (le_div_iff₀ hN).2
      dsimp [N]
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hnR)]
    have hhi : (k + 1 : ℝ) / N ≤ 1 := by
      apply (div_le_iff₀ hN).2
      have : (k : ℝ) ≤ n := by exact_mod_cast hk
      dsimp [N]
      linarith
    exact ⟨s, hs, ⟨hlo.trans hs.1.le, hs.2.le.trans hhi⟩, by
      simpa only [u, N, g, Nat.cast_succ] using he⟩
  have hgoodB (k : ℕ) (hk : k ≤ n) (hk' : (n : ℝ) * p / 4 < k) : |u k - L| ≤ 2 * C := by
    obtain ⟨s, _, hs, he⟩ := hgood k hk hk'
    rw [he]
    exact (abs_sub _ _).trans (by linarith [hC x hx s hs])
  have hglobal := average_bound hp.le hp1 n u L (2 * C) 0 ((1 + C) * N) (by positivity) (by
    intro k hk
    split_ifs with h
    · linarith [hall k, hC0]
    · simpa using hgoodB k hk (lt_of_not_ge h))
  rw [hsum]
  constructor
  · simpa [N, E, mul_assoc] using hglobal.trans (show _ ≤ 2 * C + 1 by
      simp only [zero_mul, add_zero]
      have hEe : (1 + C) * N * Real.exp (-(n : ℝ) * p / 4) < 1 := by
        simpa [E, N, mul_assoc] using hE
      linarith)
  intro hxd
  let A : ℝ := 2 * C / (δ / 2 * N) ^ 2
  have hA : 0 ≤ A := by positivity
  have hlocal := average_bound hp.le hp1 n u L (ε / 3) A ((1 + C) * N) (by positivity) (by
    intro k hk
    split_ifs with h
    · linarith [hall k, mul_nonneg hA (sq_nonneg ((n : ℝ) * p - k))]
    · have hg := hgoodB k hk (lt_of_not_ge h)
      by_cases ht : |(n : ℝ) * p - k| ≤ δ / 2 * N
      · obtain ⟨s, hs, _, he⟩ := hgood k hk (lt_of_not_ge h)
        have hsp : |s - p| < δ := by
          refine (abs_diff_grid hp.le hp1 hs).trans_lt ((div_lt_iff₀ hN).2 ?_)
          nlinarith only [ht, hNδ]
        have hh := hδc (x := (x,s)) (by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt hxd hsp)
        rw [Real.dist_eq] at hh
        rw [he]
        exact hh.le.trans (by linarith [mul_nonneg hA (sq_nonneg ((n : ℝ) * p - k))])
      · have hsq : (δ / 2 * N) ^ 2 ≤ ((n : ℝ) * p - k) ^ 2 := by
          rw [← sq_abs ((n : ℝ) * p - k)]
          exact pow_le_pow_left₀ (by positivity) (lt_of_not_ge ht).le 2
        have heq : A * (δ / 2 * N) ^ 2 = 2 * C := by
          dsimp only [A]
          exact div_mul_cancel₀ _ (by positivity)
        have hge := mul_le_mul_of_nonneg_left hsq hA
        rw [heq] at hge
        linarith)
  have hnPN : (n : ℝ) * p * (1 - p) ≤ N := by
    calc
      _ ≤ (n : ℝ) * p := mul_le_of_le_one_right (by positivity) (by linarith)
      _ ≤ (n : ℝ) := mul_le_of_le_one_right (by positivity) hp1
      _ ≤ N := by dsimp [N]; linarith
  have hAV : A * N = V n := by
    dsimp [A, V, N]
    field_simp [hδ.ne', show (n + 1 : ℝ) ≠ 0 by positivity]
  have hvar := mul_le_mul_of_nonneg_left hnPN hA
  rw [hAV] at hvar
  have hE'' : (1 + C) * N * Real.exp (-(n : ℝ) * p / 4) < ε / 3 := by
    simpa [E, N, mul_assoc] using hE'
  exact hlocal.trans_lt (by linarith only [hvar, hV', hE''])



private theorem deviation_probability {B : Type} [MeasurableSpace B] (M : Market B)
    (hM : M.Standing) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (M.F n).real {D | δ ≤ |D / n - M.d|}) atTop (𝓝 0) := by
  let c := ENNReal.ofReal (δ ^ 2)
  have hc : c ≠ 0 := by simp [c, hδ.ne']
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let J : ℕ → ENNReal := fun n => ∫⁻ D, ENNReal.ofReal ((D / n - M.d) ^ 2) ∂(M.F n)
  have hJ : Tendsto J atTop (𝓝 0) := hM.2.2.2.1
  have hJd : Tendsto (fun n => J n / c) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.div_const hJ (Or.inr hc)
  have hJr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hJd
  apply squeeze_zero' (g := fun n => (J n / c).toReal)
  · exact Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)
  · filter_upwards [hJd.eventually_lt_const (show 0 < (1 : ENNReal) from zero_lt_one)] with n hn
    apply ENNReal.toReal_mono (ne_top_of_lt hn)
    apply (ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl hct)).2
    rw [mul_comm]
    have hm : Measurable (fun D : ℝ => ENNReal.ofReal ((D / n - M.d) ^ 2)) := by fun_prop
    refine (mul_le_mul_of_nonneg_left (measure_mono ?_) (show 0 ≤ c from zero_le)).trans
      (mul_meas_ge_le_lintegral hm c)
    intro D hD
    apply ENNReal.ofReal_le_ofReal
    rw [← sq_abs (D / n - M.d)]
    exact pow_le_pow_left₀ hδ.le hD 2
  · simpa only [Function.comp_def, ENNReal.toReal_zero] using hJr

private theorem large_demand_deviation {B : Type} [MeasurableSpace B] (M : Market B)
    (hM : M.Standing) :
    Tendsto (fun n : ℕ => (n : ℝ) * (M.F n).real {D | D / n ∉ Set.Icc (M.d / 2) (2 * M.d)})
      atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hM.2.2.2.2.1
  simpa only [Function.comp_def, ENNReal.toReal_zero, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    measureReal_def] using h


private theorem slope_integral {B : Type} [MeasurableSpace B] (M : Market B)
    (hM : M.Standing) (n : ℕ) (p : ℝ) :
    deriv (M.q (n + 1)) p =
      ∫ D, binomialSlope n p (fun k => M.Ω D k) ∂(M.F (n + 1)) := by
  have hInt := allocation_integrable M hM (n + 1)
  have h := weighted_deriv (fun k => ∫ D, M.Ω D k ∂(M.F (n + 1))) n p
  have he := h.deriv
  change _ = binomialSlope n p (fun k => ∫ D, M.Ω D k ∂(M.F (n + 1))) at he
  rw [show (fun m => ∑ k ∈ Finset.range (n + 2), weight (n + 1) k m *
      ∫ D, M.Ω D k ∂(M.F (n + 1))) = M.q (n + 1) by funext; simp only [weight_eq, Market.q]] at he
  rw [he]
  unfold binomialSlope
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, integral_sub (hInt (k + 1)) (hInt k)]
  · intro k _
    exact ((hInt (k + 1)).sub (hInt k)).const_mul _

private theorem slope_bound {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    {f : ℕ → ℝ} {C : ℝ} (hf : ∀ k, f k ∈ Set.Icc 0 C) :
    |binomialSlope n p f| ≤ (n + 1 : ℝ) * C := by
  have hN : 0 ≤ (n + 1 : ℝ) := by positivity
  rw [binomialSlope, abs_mul, abs_of_nonneg hN]
  apply mul_le_mul_of_nonneg_left _ hN
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), weight n k p * C := by
      apply Finset.sum_le_sum
      intro k _
      have hw := weight_nonneg hp hp1 n k
      rw [abs_mul, abs_of_nonneg hw]
      apply mul_le_mul_of_nonneg_left _ hw
      have h1 := hf k
      have h2 := hf (k + 1)
      exact abs_le.mpr ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    _ = C := by rw [← Finset.sum_mul, weight_sum, one_mul]


private theorem derivative_limit {B : Type} [MeasurableSpace B] (M : Market B)
    (hM : M.Standing) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => deriv (M.q n) p) atTop (𝓝 (slopeFun M.ω (M.d,p))) := by
  apply (tendsto_add_atTop_iff_nat 1).1
  rw [Metric.tendsto_nhds]
  intro ε hε
  let L := slopeFun M.ω (M.d,p)
  change ∀ᶠ n : ℕ in atTop, dist (deriv (M.q (n + 1)) p) L < ε
  obtain ⟨C, hC, hsmooth⟩ := smooth_slope_uniform hM.2.2.2.2.2.2.1 hM.1 hp hp1.le
  obtain ⟨δ, hδ, hs⟩ := hsmooth (ε / 8) (by positivity)
  let η := min (ε / 8) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  obtain ⟨K, hK⟩ := hM.2.2.2.2.2.2.2.2.2.1
  have hK0 : 0 ≤ K := (hK 0 0 le_rfl le_rfl).1.trans (hK 0 0 le_rfl le_rfl).2
  let H := 1 + K + |L|
  have hH : 0 ≤ H := by positivity
  have hfart := (deviation_probability M hM hδ).const_mul (C + 1)
  have hbadt := (large_demand_deviation M hM).const_mul H
  rw [mul_zero] at hfart hbadt
  filter_upwards [hs, error_slope_small M hM hp hp1 hη,
    (hfart.comp (tendsto_add_atTop_nat 1)).eventually_lt_const (show 0 < ε / 4 by positivity),
    (hbadt.comp (tendsto_add_atTop_nat 1)).eventually_lt_const (show 0 < ε / 4 by positivity)]
    with n hn herr hfar hbad
  let N : ℝ := n + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let m := M.F (n + 1)
  have : IsProbabilityMeasure m := (hM.2.1 (n + 1)).1
  let f := fun D : ℝ => binomialSlope n p (fun k => M.Ω D k)
  let far : Set ℝ := {D | δ ≤ |D / N - M.d|}
  let bad : Set ℝ := {D | D / N ∉ Set.Icc (M.d / 2) (2 * M.d)}
  have hfar' : (C + 1) * m.real far < ε / 4 := by
    simpa only [Function.comp_apply, m, far, N, Nat.cast_succ] using hfar
  have hbad' : H * (N * m.real bad) < ε / 4 := by
    simpa only [Function.comp_apply, m, bad, N, Nat.cast_succ] using hbad
  have hF : MeasurableSet far := measurableSet_le measurable_const (by fun_prop)
  have hB : MeasurableSet bad := (isClosed_Icc.measurableSet.preimage (show Measurable
      (fun D : ℝ => D / N) by fun_prop)).compl
  have hbnd : ∀ᵐ D ∂m, |f D - L| ≤ ε / 4 + far.indicator (fun _ => C + 1) D +
      bad.indicator (fun _ => H * N) D := by
    filter_upwards [demand_ae_nonneg M hM (n + 1)] with D hD
    by_cases hDb : D ∈ bad
    · rw [Set.indicator_of_mem hDb]
      have hf := slope_bound hp.le hp1.le n (fun k => allocation_bound M hM hK hD
        (Nat.cast_nonneg (α := ℝ) k))
      have hfl : |f D - L| ≤ H * N := (abs_sub _ _).trans (by
        change |f D| ≤ N * (1 + K) at hf
        dsimp [H]
        nlinarith [mul_nonneg (sub_nonneg.mpr hN1) (abs_nonneg L)])
      by_cases hDf : D ∈ far
      · rw [Set.indicator_of_mem hDf]
        linarith
      · rw [Set.indicator_of_notMem hDf]
        linarith
    · rw [Set.indicator_of_notMem hDb, add_zero]
      have hDx : D / N ∈ Set.Icc (M.d / 2) (2 * M.d) := not_not.mp hDb
      have hDlo : N * (M.d / 2) ≤ D := by
        have hh := (le_div_iff₀ hN).1 hDx.1
        linarith
      let g := fun k : ℕ => M.ω (D / N / ((k : ℝ) / N))
      have hdiff : f D - binomialSlope n p g = binomialSlope n p (fun k => M.l D k) := by
        rw [binomialSlope_sub]
        congr 1
        funext k
        dsimp only [g]
        rw [div_div_div_cancel_right₀ hN.ne',
          hM.2.2.2.2.2.2.2.2.2.2.2.1 D k hD (Nat.cast_nonneg k), add_sub_cancel_left]
      have he : |f D - binomialSlope n p g| < η := by rw [hdiff]; exact herr D hDlo
      obtain ⟨hu, hu'⟩ := hn (D / N) hDx
      change |binomialSlope n p g - L| ≤ C at hu
      change |D / N - M.d| < δ → |binomialSlope n p g - L| < ε / 8 at hu'
      have htriangle : |f D - L| ≤ |f D - binomialSlope n p g| + |binomialSlope n p g - L| := by
        have h := abs_add_le (f D - binomialSlope n p g) (binomialSlope n p g - L)
        rwa [sub_add_sub_cancel] at h
      by_cases hDf : D ∈ far
      · rw [Set.indicator_of_mem hDf]
        linarith [min_le_right (ε / 8) (1 : ℝ)]
      · rw [Set.indicator_of_notMem hDf, add_zero]
        have hnear : |D / N - M.d| < δ := lt_of_not_ge hDf
        linarith [hu' hnear, min_le_left (ε / 8) (1 : ℝ)]
  have hfI : Integrable f m := by
    unfold f binomialSlope
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro k _
    exact ((allocation_integrable M hM (n + 1) (k + 1)).sub
      (allocation_integrable M hM (n + 1) k)).const_mul _
  have hFint : Integrable (far.indicator (fun _ => C + 1)) m := (integrable_const _).indicator hF
  have hBint : Integrable (bad.indicator (fun _ => H * N)) m := (integrable_const _).indicator hB
  have hεint : Integrable (fun _ : ℝ => ε / 4) m := integrable_const _
  have hI := norm_integral_le_of_norm_le ((hεint.add hFint).add hBint)
    (f := fun D => f D - L) (hbnd.mono (fun D h => by simpa [Real.norm_eq_abs] using h))
  simp only [Real.norm_eq_abs, integral_sub hfI (integrable_const L), integral_const,
    probReal_univ, one_smul] at hI
  rw [integral_add' (hεint.add hFint) hBint, integral_add' hεint hFint] at hI
  simp only [integral_const, probReal_univ, integral_indicator_const _ hF,
    integral_indicator_const _ hB, smul_eq_mul] at hI
  rw [Real.dist_eq, slope_integral M hM n p]
  change |(∫ D, f D ∂m) - L| < ε
  refine hI.trans_lt ?_
  rw [mul_comm (m.real far), mul_comm (m.real bad), mul_assoc]
  linarith

end EquilibriumExperiment.Gradient

open EquilibriumExperiment.Gradient

theorem solution {B : Type} [MeasurableSpace B] (M : Market B) (hM : M.Standing)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    (∀ n : ℕ, deriv (M.q n) μ ≤ 0) ∧
    HasDerivAt (fun m : ℝ => M.ω (M.d / m)) (-deriv M.ω (M.d / μ) * (M.d / μ ^ 2)) μ ∧
    (μ < 1 → Tendsto (fun n : ℕ => deriv (M.q n) μ) atTop
      (𝓝 (-deriv M.ω (M.d / μ) * (M.d / μ ^ 2)))) := by
  exact ⟨q_deriv_nonpos M hM hμ0.le hμ1, hasDerivAt_ratio hM.2.2.2.2.2.2.1 hM.1 hμ0,
    fun hμ => derivative_limit M hM hμ0 hμ⟩
