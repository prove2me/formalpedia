-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.poisson_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:54:20.125065+00:00
-- url     : https://prove2.me/submissions/e95f6b1a-b343-4600-aad3-3846fa6c9515

import Mathlib
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal
namespace PINEQ
noncomputable def w (r : ℝ≥0) (n : ℕ) : ℝ := exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)
lemma w_nonneg (r : ℝ≥0) (n : ℕ) : 0 ≤ w r n := by unfold w; positivity
lemma w_succ (r : ℝ≥0) (n : ℕ) : w r (n + 1) * ((n : ℝ) + 1) = (r : ℝ) * w r n := by
  unfold w
  rw [Nat.factorial_succ]; push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring
lemma hasSum_w (r : ℝ≥0) : HasSum (w r) 1 := hasSum_one_poissonMeasure r
lemma hasSum_shift (r : ℝ≥0) (f : ℕ → ℝ) (S : ℝ) (h : HasSum (fun n => w r n * f (n + 1)) S) :
    HasSum (fun n => w r n * ((n : ℝ) * f n)) ((r : ℝ) * S) := by
  rw [← hasSum_nat_add_iff' 1]
  have key : ∀ n : ℕ, w r (n + 1) * (((n : ℝ) + 1) * f (n + 1)) = (r : ℝ) * (w r n * f (n + 1)) := by
    intro n; rw [← mul_assoc, w_succ, mul_assoc]
  simp only [Nat.cast_add, Nat.cast_one, key, Finset.sum_range_one, Nat.cast_zero, zero_mul,
    mul_zero, sub_zero]
  exact h.mul_left _
lemma summable_mom (r : ℝ≥0) : ∀ q : ℕ, Summable (fun n => w r n * (n : ℝ) ^ q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases q with _ | q
    · simpa using (hasSum_w r).summable
    · have hs : Summable (fun n => w r n * ((n : ℝ) + 1) ^ q) := by
        have : (fun n : ℕ => w r n * ((n : ℝ) + 1) ^ q) =
            fun n => ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * (w r n * (n : ℝ) ^ i) := by
          funext n
          rw [add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [one_pow, mul_one]; ring
        rw [this]
        exact summable_sum fun i hi =>
          (ih i (Nat.lt_succ_of_le (Finset.mem_range_succ_iff.mp hi))).mul_left _
      have := hasSum_shift r (fun n => (n : ℝ) ^ q) _ (by simpa using hs.hasSum)
      convert this.summable using 1
      funext n; ring
noncomputable def E (r : ℝ≥0) (q : ℕ) : ℝ := ∑' n, w r n * (n : ℝ) ^ q
lemma E_zero (r : ℝ≥0) : E r 0 = 1 := by simpa [E] using (hasSum_w r).tsum_eq
lemma E_nonneg (r : ℝ≥0) (q : ℕ) : 0 ≤ E r q :=
  tsum_nonneg fun n => mul_nonneg (w_nonneg r n) (by positivity)
lemma E_succ (r : ℝ≥0) (q : ℕ) :
    E r (q + 1) = (r : ℝ) * ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * E r i := by
  have hfun : (fun n : ℕ => w r n * ((n : ℝ) + 1) ^ q) =
      fun n => ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * (w r n * (n : ℝ) ^ i) := by
    funext n
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [one_pow, mul_one]; ring
  have hS : HasSum (fun n : ℕ => w r n * ((n : ℝ) + 1) ^ q)
      (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * E r i) := by
    rw [hfun]
    exact hasSum_sum fun i _ => ((summable_mom r i).hasSum.mul_left _)
  have := hasSum_shift r (fun n => (n : ℝ) ^ q) _ (by simpa using hS)
  have e : E r (q + 1) = ∑' n, w r n * ((n : ℝ) * (n : ℝ) ^ q) := by
    unfold E; congr 1; funext n; ring
  rw [e, this.tsum_eq]
lemma E_bound_ge1 (r : ℝ≥0) (hr : (1 : ℝ) ≤ r) : ∀ q : ℕ, E r q ≤ (q : ℝ) ^ q * (r : ℝ) ^ q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases q with _ | q
    · simp [E_zero]
    · rw [E_succ]
      have h1 : ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * E r i ≤
          ∑ i ∈ Finset.range (q + 1), ((q : ℝ) * r) ^ i * 1 ^ (q - i) * (q.choose i : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hiq : i ≤ q := Finset.mem_range_succ_iff.mp hi
        have := ih i (Nat.lt_succ_of_le hiq)
        have h2 : (i : ℝ) ^ i * (r : ℝ) ^ i ≤ ((q : ℝ) * r) ^ i := by
          rw [mul_pow]; gcongr
        simp only [one_pow, mul_one]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (this.trans h2) (by positivity)
      rw [← add_pow] at h1
      have h3 : ((q : ℝ) * r + 1) ^ q ≤ (((q : ℝ) + 1) * r) ^ q := by
        gcongr; nlinarith
      calc (r : ℝ) * ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * E r i
          ≤ (r : ℝ) * (((q : ℝ) + 1) * r) ^ q := by
            gcongr; exact h1.trans h3
        _ = ((q : ℝ) + 1) ^ q * (r : ℝ) ^ (q + 1) := by rw [mul_pow, pow_succ]; ring
        _ ≤ ((q + 1 : ℕ) : ℝ) ^ (q + 1) * (r : ℝ) ^ (q + 1) := by
            push_cast
            gcongr <;> first | linarith | omega
lemma E_bound_le1 (r : ℝ≥0) (hr : (r : ℝ) ≤ 1) : ∀ q : ℕ, 1 ≤ q → E r q ≤ (q : ℝ) ^ q * r := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq
    rcases q with _ | q
    · omega
    · rw [E_succ]
      have h1 : ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * E r i ≤
          ∑ i ∈ Finset.range (q + 1), (q : ℝ) ^ i * 1 ^ (q - i) * (q.choose i : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hiq : i ≤ q := Finset.mem_range_succ_iff.mp hi
        have hb : E r i ≤ (q : ℝ) ^ i := by
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · simp [E_zero]
          · have := ih i (Nat.lt_succ_of_le hiq) hi0
            calc E r i ≤ (i : ℝ) ^ i * r := this
              _ ≤ (i : ℝ) ^ i * 1 := by gcongr
              _ ≤ (q : ℝ) ^ i := by rw [mul_one]; gcongr
        simp only [one_pow, mul_one]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hb (by positivity)
      rw [← add_pow] at h1
      calc (r : ℝ) * ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * E r i
          ≤ (r : ℝ) * ((q : ℝ) + 1) ^ q := by gcongr
        _ ≤ ((q + 1 : ℕ) : ℝ) ^ (q + 1) * r := by
            push_cast
            rw [mul_comm]
            gcongr <;> first | linarith | omega
lemma E_bound (r : ℝ≥0) (q : ℕ) (hq : 1 ≤ q) : E r q ≤ (q : ℝ) ^ q * max (r : ℝ) ((r : ℝ) ^ q) := by
  rcases le_total (r : ℝ) 1 with h | h
  · exact (E_bound_le1 r h q hq).trans (by gcongr; exact le_max_left _ _)
  · exact (E_bound_ge1 r h q).trans (by gcongr; exact le_max_right _ _)
lemma integral_eq (r : ℝ≥0) (f : ℕ → ℝ) : ∫ n, f n ∂poissonMeasure r = ∑' n, w r n * f n := by
  rw [integral_poissonMeasure]; rfl
lemma integrable_of_summable (r : ℝ≥0) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (h : Summable (fun n => w r n * f n)) : Integrable f (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  convert h using 2 with n
  rw [Real.norm_of_nonneg (hf n)]; rfl
lemma hasSum_w_exp (r : ℝ≥0) (s : ℝ) :
    HasSum (fun n => w r n * exp (s * n)) (exp ((r : ℝ) * (exp s - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * exp s)).mul_left (exp (-(r : ℝ)))
  have hf : (fun n : ℕ => w r n * exp (s * n)) =
      fun i => exp (-(r : ℝ)) * (((r : ℝ) * exp s) ^ i / (i.factorial : ℝ)) := by
    funext n; unfold w; rw [mul_pow, mul_comm s, Real.exp_nat_mul]; ring
  have hv : exp ((r : ℝ) * (exp s - 1)) = exp (-(r : ℝ)) * NormedSpace.exp ((r : ℝ) * exp s) := by
    rw [← Real.exp_eq_exp_ℝ, ← exp_add]; ring_nf
  rw [hf, hv]; exact h
lemma mgf_eq (r : ℝ≥0) (t : ℝ) :
    mgf (fun n : ℕ => (n : ℝ)) (poissonMeasure r) t = exp ((r : ℝ) * (exp t - 1)) := by
  unfold mgf
  rw [integral_eq]
  exact (hasSum_w_exp r t).tsum_eq
lemma integrable_exp (r : ℝ≥0) (t : ℝ) :
    Integrable (fun n : ℕ => exp (t * (n : ℝ))) (poissonMeasure r) :=
  integrable_of_summable r _ (fun n => (exp_pos _).le) (hasSum_w_exp r t).summable
lemma exp_neg_le (v : ℝ) (hv : 0 ≤ v) : exp (-v) ≤ 1 - v + v ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hv
  have hpos : 0 < 1 + v + v ^ 2 / 2 := by positivity
  rw [exp_neg]
  calc (exp v)⁻¹ ≤ (1 + v + v ^ 2 / 2)⁻¹ := inv_anti₀ hpos h1
    _ ≤ 1 - v + v ^ 2 / 2 := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith [sq_nonneg (v ^ 2)]
lemma abs_pow_le (q : ℕ) (hq : 1 ≤ q) (t : ℝ) (ht : 0 < t) (y : ℝ) :
    |y| ^ q ≤ ((q : ℝ) / (exp 1 * t)) ^ q * (exp (t * y) + exp (-(t * y))) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set z := t * |y| / q with hz
  have hz0 : 0 ≤ z := by positivity
  have h1 : z ^ q ≤ exp (t * |y| - q) := by
    have := Real.add_one_le_exp (z - 1)
    calc z ^ q ≤ exp (z - 1) ^ q := by gcongr; linarith
      _ = exp (t * |y| - q) := by
        rw [← Real.exp_nat_mul]; congr 1; rw [hz]; field_simp
  have h2 : |y| ^ q = ((q : ℝ) / t) ^ q * z ^ q := by
    rw [← mul_pow]; congr 1; rw [hz]; field_simp
  have h3 : exp (t * |y| - q) = exp (t * |y|) / exp 1 ^ q := by
    rw [← Real.exp_nat_mul, ← exp_sub]; ring_nf
  have h4 : exp (t * |y|) ≤ exp (t * y) + exp (-(t * y)) := by
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [exp_pos (-(t * y))]
    · rw [h]; have := exp_pos (t * y); rw [show t * -y = -(t * y) by ring]; linarith
  rw [h2]
  calc ((q : ℝ) / t) ^ q * z ^ q ≤ ((q : ℝ) / t) ^ q * (exp (t * |y|) / exp 1 ^ q) := by
        rw [← h3]; gcongr
    _ = ((q : ℝ) / (exp 1 * t)) ^ q * exp (t * |y|) := by
        rw [div_pow, div_pow, mul_pow]; field_simp
    _ ≤ _ := by gcongr
lemma central_summable_bound (r : ℝ≥0) (q : ℕ) (hq : 1 ≤ q) (t : ℝ) (ht : 0 < t) :
    Summable (fun n => w r n * |(n : ℝ) - r| ^ q) ∧
    ∑' n, w r n * |(n : ℝ) - r| ^ q ≤ ((q : ℝ) / (exp 1 * t)) ^ q *
      (exp ((r : ℝ) * (exp t - 1 - t)) + exp ((r : ℝ) * (exp (-t) - 1 + t))) := by
  set K := ((q : ℝ) / (exp 1 * t)) ^ q
  have hS : HasSum (fun n => w r n * (K * (exp (t * ((n : ℝ) - r)) + exp (-(t * ((n : ℝ) - r))))))
      (K * (exp ((r : ℝ) * (exp t - 1 - t)) + exp ((r : ℝ) * (exp (-t) - 1 + t)))) := by
    have ha := (hasSum_w_exp r t).mul_left (exp (-(t * r)))
    have hb := (hasSum_w_exp r (-t)).mul_left (exp (t * r))
    have := (ha.add hb).mul_left K
    have hf : (fun n : ℕ => w r n * (K * (exp (t * ((n : ℝ) - r)) + exp (-(t * ((n : ℝ) - r)))))) =
        fun i => K * (exp (-(t * r)) * (w r i * exp (t * i)) + exp (t * r) * (w r i * exp (-t * i))) := by
      funext n
      have e1 : exp (t * ((n : ℝ) - r)) = exp (-(t * r)) * exp (t * n) := by
        rw [← exp_add]; ring_nf
      have e2 : exp (-(t * ((n : ℝ) - r))) = exp (t * r) * exp (-t * n) := by
        rw [← exp_add]; ring_nf
      rw [e1, e2]; ring
    have hv : K * (exp ((r : ℝ) * (exp t - 1 - t)) + exp ((r : ℝ) * (exp (-t) - 1 + t))) =
        K * (exp (-(t * r)) * exp ((r : ℝ) * (exp t - 1)) + exp (t * r) * exp ((r : ℝ) * (exp (-t) - 1))) := by
      rw [← exp_add, ← exp_add]; ring_nf
    rw [hf, hv]; exact this
  have hle : ∀ n : ℕ, w r n * |(n : ℝ) - r| ^ q ≤
      w r n * (K * (exp (t * ((n : ℝ) - r)) + exp (-(t * ((n : ℝ) - r))))) :=
    fun n => mul_le_mul_of_nonneg_left (abs_pow_le q hq t ht _) (w_nonneg r n)
  have hsum : Summable (fun n => w r n * |(n : ℝ) - r| ^ q) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (w_nonneg r n) (by positivity)) hle hS.summable
  exact ⟨hsum, (hsum.tsum_le_tsum hle hS.summable).trans_eq hS.tsum_eq⟩
lemma central_bound (r : ℝ≥0) (q : ℕ) (hq : 1 ≤ q) (hr : (1 : ℝ) ≤ r) :
    ∑' n, w r n * |(n : ℝ) - r| ^ q ≤ (2 * q : ℝ) ^ q * Real.rpow r ((q : ℝ) / 2) := by
  have hr0 : (0 : ℝ) < r := by linarith
  set s := Real.sqrt (r : ℝ) with hs
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hr
  have hs0 : 0 < s := by linarith
  have hss : s * s = r := Real.mul_self_sqrt hr0.le
  set t := 1 / s
  have ht : 0 < t := by positivity
  have ht1 : |t| ≤ 1 := by
    rw [abs_of_pos ht]; exact div_le_one_of_le₀ hs1 hs0.le
  have hrt : (r : ℝ) * t ^ 2 = 1 := by
    simp only [t]; rw [← hss]; field_simp
  obtain ⟨-, hb⟩ := central_summable_bound r q hq t ht
  have hA : exp ((r : ℝ) * (exp t - 1 - t)) ≤ exp 1 := by
    apply exp_le_exp.mpr
    have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht1)).2
    calc (r : ℝ) * (exp t - 1 - t) ≤ r * t ^ 2 := by gcongr
      _ = 1 := hrt
  have hB : exp ((r : ℝ) * (exp (-t) - 1 + t)) ≤ exp 1 := by
    apply exp_le_exp.mpr
    have ht1' : |-t| ≤ 1 := by rwa [abs_neg]
    have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht1')).2
    calc (r : ℝ) * (exp (-t) - 1 + t) = r * (exp (-t) - 1 - -t) := by ring
      _ ≤ r * (-t) ^ 2 := by gcongr
      _ = 1 := by rw [neg_sq]; exact hrt
  have hK : ((q : ℝ) / (exp 1 * t)) = q * s / exp 1 := by
    simp only [t]; field_simp
  have hrp : Real.rpow r ((q : ℝ) / 2) = s ^ q := by
    show (r : ℝ) ^ ((q : ℝ) / 2) = s ^ q
    rw [Real.rpow_div_two_eq_sqrt _ hr0.le, Real.rpow_natCast]
  refine hb.trans ?_
  rw [hK, hrp]
  have he1 : exp 1 ≤ exp 1 ^ q := by
    calc exp 1 = exp 1 ^ 1 := (pow_one _).symm
      _ ≤ exp 1 ^ q := pow_le_pow_right₀ (one_le_exp (by norm_num)) hq
  have h2q : (2 : ℝ) ≤ 2 ^ q := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq
  have hepos : 0 < exp 1 := exp_pos 1
  calc (q * s / exp 1) ^ q * (exp ((r : ℝ) * (exp t - 1 - t)) + exp ((r : ℝ) * (exp (-t) - 1 + t)))
      ≤ (q * s / exp 1) ^ q * (2 * exp 1) := by gcongr; linarith
    _ = ((q : ℝ) ^ q * s ^ q) * (2 * exp 1 / exp 1 ^ q) := by
        rw [div_pow, mul_pow]; field_simp
    _ ≤ ((q : ℝ) ^ q * s ^ q) * 2 ^ q := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        nlinarith
    _ = (2 * q : ℝ) ^ q * s ^ q := by rw [mul_pow]; ring
lemma upper_tail (r : ℝ≥0) (u : ℝ) (hu : 0 < u) :
    poissonMeasure r {x : ℕ | (1 + u) * (r : ℝ) ≤ x} ≤
      ENNReal.ofReal (Real.rpow (Real.exp u / Real.rpow (1 + u) (1 + u)) r) := by
  have h1u : (0 : ℝ) < 1 + u := by linarith
  have ht : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
  have h := measure_ge_le_exp_mul_mgf (X := fun n : ℕ => (n : ℝ)) (μ := poissonMeasure r)
    ((1 + u) * (r : ℝ)) ht (integrable_exp r _)
  rw [mgf_eq, ← exp_add, Real.exp_log h1u] at h
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine h.trans (le_of_eq ?_)
  have hb : 0 < Real.exp u / (1 + u) ^ (1 + u) := by
    apply div_pos (exp_pos _); exact Real.rpow_pos_of_pos h1u _
  show _ = (Real.exp u / (1 + u) ^ (1 + u)) ^ (r : ℝ)
  rw [Real.rpow_def_of_pos hb, Real.log_div (exp_pos _).ne' (Real.rpow_pos_of_pos h1u _).ne',
    Real.log_exp, Real.log_rpow h1u]
  congr 1; ring
lemma lower_tail (r : ℝ≥0) (v : ℝ) (hv0 : 0 < v) :
    poissonMeasure r {x : ℕ | (x : ℝ) ≤ (1 - v) * (r : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(v ^ 2) * r / 2)) := by
  have h := measure_le_le_exp_mul_mgf (X := fun n : ℕ => (n : ℝ)) (μ := poissonMeasure r)
    ((1 - v) * (r : ℝ)) (t := -v) (by linarith) (integrable_exp r _)
  rw [mgf_eq, ← exp_add] at h
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine h.trans (exp_le_exp.mpr ?_)
  have := exp_neg_le v hv0.le
  have hr : (0 : ℝ) ≤ r := r.2
  nlinarith
lemma four_pow (q : ℕ) (hq : 1 ≤ q) (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) : (a + b + c + d) ^ q ≤ 4 ^ (q - 1) * (a ^ q + b ^ q + c ^ q + d ^ q) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 4))) (f := ![a, b, c, d])
    (by intro i _; fin_cases i <;> simp [ha, hb, hc, hd]) m
  simp [Fin.sum_univ_four] at this
  simpa [add_assoc] using this
end PINEQ
open PINEQ in
theorem solution (lam : ℝ≥0) (q : ℕ) (hq : 1 ≤ q)
    (u v : ℝ) (hu : 0 < u) (hv0 : 0 < v) (hv1 : v < 1) :
    let μ := poissonMeasure lam
    let ν := μ.prod μ
    Integrable (fun x : ℕ => (x : ℝ) ^ q) μ ∧
    Integrable (fun x : ℕ => |(x : ℝ) - (lam : ℝ)| ^ q) μ ∧
    Integrable (fun xy : ℕ × ℕ => (1 + (xy.1 : ℝ) + xy.2 + (lam : ℝ)) ^ q) ν ∧
    (∫ x : ℕ, (x : ℝ) ^ q ∂μ) ≤ (q : ℝ) ^ q * max (lam : ℝ) ((lam : ℝ) ^ q) ∧
    ((1 : ℝ) ≤ lam → (∫ x : ℕ, |(x : ℝ) - (lam : ℝ)| ^ q ∂μ) ≤
      (2 * q : ℝ) ^ q * Real.rpow lam ((q : ℝ) / 2)) ∧
    (∫ xy : ℕ × ℕ, (1 + (xy.1 : ℝ) + xy.2 + (lam : ℝ)) ^ q ∂ν) ≤
      (4 * q : ℝ) ^ q * (1 + (lam : ℝ)) ^ q ∧
    μ {x : ℕ | (1 + u) * (lam : ℝ) ≤ x} ≤
      ENNReal.ofReal (Real.rpow (Real.exp u / Real.rpow (1 + u) (1 + u)) lam) ∧
    μ {x : ℕ | (x : ℝ) ≤ (1 - v) * (lam : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(v ^ 2) * lam / 2)) := by
  intro μ ν
  have hl : (0 : ℝ) ≤ lam := lam.2
  have hI1 : Integrable (fun x : ℕ => (x : ℝ) ^ q) μ :=
    integrable_of_summable lam _ (fun n => by positivity) (summable_mom lam q)
  have hI2 : Integrable (fun x : ℕ => |(x : ℝ) - (lam : ℝ)| ^ q) μ :=
    integrable_of_summable lam _ (fun n => by positivity)
      (central_summable_bound lam q hq 1 one_pos).1
  have hE : (∫ x : ℕ, (x : ℝ) ^ q ∂μ) = E lam q := integral_eq lam _
  set g : ℕ × ℕ → ℝ := fun xy => 4 ^ (q - 1) * (1 + (xy.1 : ℝ) ^ q + (xy.2 : ℝ) ^ q + (lam : ℝ) ^ q)
  have hgI : Integrable g ν := by
    have h1 := hI1.comp_fst μ
    have h2 := hI1.comp_snd μ
    exact (((integrable_const (1 : ℝ)).add h1).add h2 |>.add (integrable_const _)).const_mul _
  have hfle : ∀ xy : ℕ × ℕ, ‖(1 + (xy.1 : ℝ) + xy.2 + (lam : ℝ)) ^ q‖ ≤ g xy := by
    intro xy
    rw [Real.norm_of_nonneg (by positivity)]
    have := four_pow q hq 1 (xy.1 : ℝ) (xy.2 : ℝ) lam (by norm_num) (by positivity) (by positivity) hl
    simpa [g] using this
  have hI3 : Integrable (fun xy : ℕ × ℕ => (1 + (xy.1 : ℝ) + xy.2 + (lam : ℝ)) ^ q) ν :=
    hgI.mono' (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall hfle)
  have hgint : ∫ xy, g xy ∂ν = 4 ^ (q - 1) * (1 + E lam q + E lam q + (lam : ℝ) ^ q) := by
    have h1 := hI1.comp_fst μ
    have h2 := hI1.comp_snd μ
    have i1 : Integrable (fun a : ℕ × ℕ => (1 : ℝ) + (a.1 : ℝ) ^ q) ν := (integrable_const _).add h1
    have i2 : Integrable (fun a : ℕ × ℕ => (1 : ℝ) + (a.1 : ℝ) ^ q + (a.2 : ℝ) ^ q) ν := i1.add h2
    simp only [g]
    rw [integral_const_mul, integral_add i2 (integrable_const _), integral_add i1 h2,
      integral_add (integrable_const _) h1]
    have e1 : ∫ a : ℕ × ℕ, (a.1 : ℝ) ^ q ∂ν = E lam q := by
      rw [integral_fun_fst (fun x : ℕ => (x : ℝ) ^ q)]; simp [hE, μ]
    have e2 : ∫ a : ℕ × ℕ, (a.2 : ℝ) ^ q ∂ν = E lam q := by
      rw [integral_fun_snd (fun x : ℕ => (x : ℝ) ^ q)]; simp [hE, μ]
    rw [e1, e2]; simp [ν, μ]
  refine ⟨hI1, hI2, hI3, ?_, ?_, ?_, upper_tail lam u hu, lower_tail lam v hv0⟩
  · rw [hE]; exact E_bound lam q hq
  · intro h1
    rw [PINEQ.integral_eq]; exact central_bound lam q hq h1
  · calc (∫ xy : ℕ × ℕ, (1 + (xy.1 : ℝ) + xy.2 + (lam : ℝ)) ^ q ∂ν) ≤ ∫ xy, g xy ∂ν :=
          integral_mono hI3 hgI (fun xy => (le_abs_self _).trans (by simpa using hfle xy))
      _ = 4 ^ (q - 1) * (1 + E lam q + E lam q + (lam : ℝ) ^ q) := hgint
      _ ≤ (4 * q : ℝ) ^ q * (1 + (lam : ℝ)) ^ q := by
        have hEb := E_bound lam q hq
        have hmax : max (lam : ℝ) ((lam : ℝ) ^ q) ≤ (1 + (lam : ℝ)) ^ q := by
          apply max_le
          · calc (lam : ℝ) ≤ 1 + lam := by linarith
              _ = (1 + (lam : ℝ)) ^ 1 := (pow_one _).symm
              _ ≤ (1 + (lam : ℝ)) ^ q := pow_le_pow_right₀ (by linarith) hq
          · exact pow_le_pow_left₀ hl (by linarith) q
        have hlq : (lam : ℝ) ^ q ≤ (1 + (lam : ℝ)) ^ q := pow_le_pow_left₀ hl (by linarith) q
        have h1q : (1 : ℝ) ≤ (1 + (lam : ℝ)) ^ q := one_le_pow₀ (by linarith)
        have hqq : (1 : ℝ) ≤ (q : ℝ) ^ q := one_le_pow₀ (by exact_mod_cast hq)
        have hP : 0 ≤ (1 + (lam : ℝ)) ^ q := by positivity
        have h4 : (4 : ℝ) ^ q = 4 ^ (q - 1) * 4 := by
          rw [← pow_succ]; congr 1; omega
        have hE' : E lam q ≤ (q : ℝ) ^ q * (1 + (lam : ℝ)) ^ q :=
          hEb.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
        rw [mul_pow, h4]
        have h4p : (0 : ℝ) ≤ 4 ^ (q - 1) := by positivity
        have : 1 + E lam q + E lam q + (lam : ℝ) ^ q ≤ 4 * (q : ℝ) ^ q * (1 + (lam : ℝ)) ^ q := by
          nlinarith
        calc 4 ^ (q - 1) * (1 + E lam q + E lam q + (lam : ℝ) ^ q)
            ≤ 4 ^ (q - 1) * (4 * (q : ℝ) ^ q * (1 + (lam : ℝ)) ^ q) := by gcongr
          _ = 4 ^ (q - 1) * 4 * (q : ℝ) ^ q * (1 + (lam : ℝ)) ^ q := by ring
