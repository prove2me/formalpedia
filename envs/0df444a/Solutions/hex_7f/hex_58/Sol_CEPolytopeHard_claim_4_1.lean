-- Prove2me | solution 1 for CEPolytopeHard.claim_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:01:28.324897+00:00
-- url     : https://prove2.me/submissions/eaf5dd0a-9f97-4f68-9c04-662a9c3eb1c5

import Mathlib
import Definitions.hex_99.hex_46.Def_CEPolytopeHard_bern
set_option autoImplicit false
namespace CEPolytopeHard.C41
open CEPolytopeHard Polynomial Finset
noncomputable def B (n ν : ℕ) (a : ℝ) : ℝ := (bernsteinPolynomial ℝ n ν).eval a
lemma B_eq (n ν : ℕ) (a : ℝ) : B n ν a = (n.choose ν : ℝ) * a ^ ν * (1 - a) ^ (n - ν) := by
  simp [B, bernsteinPolynomial]
lemma bern_eq (p : ℕ) (h : ℝ → ℝ → ℝ) (a b : ℝ) : bern p h a b =
    ∑ u ∈ range (p + 1), ∑ v ∈ range (p + 1), B p u a * B p v b * h ((u : ℝ) / p) ((v : ℝ) / p) := by
  simp only [bern, B_eq]
lemma B_nonneg (n ν : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ B n ν a := by
  rw [B_eq]; have := ha.1; have : 0 ≤ 1 - a := by linarith [ha.2]
  positivity
lemma B_sum (n : ℕ) (a : ℝ) : ∑ ν ∈ range (n + 1), B n ν a = 1 := by
  have := congrArg (Polynomial.eval a) (bernsteinPolynomial.sum ℝ n)
  simpa [eval_finsetSum, B] using this
lemma B_var (n : ℕ) (a : ℝ) : ∑ ν ∈ range (n + 1), ((n : ℝ) * a - ν) ^ 2 * B n ν a = n * a * (1 - a) := by
  have := congrArg (Polynomial.eval a) (bernsteinPolynomial.variance ℝ n)
  simpa [eval_finsetSum, B, nsmul_eq_mul] using this
lemma wabs_le {ι : Type*} (s : Finset ι) (w y : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * |y i| ≤ Real.sqrt (∑ i ∈ s, w i * y i ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * |y i|)
  have e1 : ∀ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * |y i|) = w i * |y i| := by
    intro i hi; rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have e2 : ∀ i ∈ s, Real.sqrt (w i) ^ 2 = w i := fun i hi => Real.sq_sqrt (hw i hi)
  have e3 : ∀ i ∈ s, (Real.sqrt (w i) * |y i|) ^ 2 = w i * y i ^ 2 := by
    intro i hi; rw [mul_pow, Real.sq_sqrt (hw i hi), sq_abs]
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3, h1, one_mul] at this
  exact this
lemma mean_abs (p : ℕ) (hp : 1 ≤ p) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∑ u ∈ range (p + 1), B p u a * |(u : ℝ) / p - a| ≤ 1 / (2 * Real.sqrt p) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  refine (wabs_le _ _ _ (fun u _ => B_nonneg p u ha) (B_sum p a)).trans ?_
  have e : ∑ u ∈ range (p + 1), B p u a * ((u : ℝ) / p - a) ^ 2 = a * (1 - a) / p := by
    have hv := B_var p a
    have : ∀ u ∈ range (p + 1), B p u a * ((u : ℝ) / p - a) ^ 2 =
        (((p : ℝ) * a - u) ^ 2 * B p u a) / (p : ℝ) ^ 2 := by
      intro u _; field_simp; ring
    rw [sum_congr rfl this, ← sum_div, hv]; field_simp
  rw [e]
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp'
  rw [Real.sqrt_le_left (by positivity)]
  rw [div_pow, mul_pow, Real.sq_sqrt hp'.le]
  rw [div_le_div_iff₀ hp' (by positivity)]
  nlinarith [sq_nonneg (a - 1/2)]
lemma lam_nonneg (h : ℝ → ℝ → ℝ) (lam : ℝ)
    (hlip : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ a' ∈ Set.Icc (0 : ℝ) 1,
      ∀ b' ∈ Set.Icc (0 : ℝ) 1, |h a b - h a' b'| ≤ lam * (|a - a'| + |b - b'|)) : 0 ≤ lam := by
  have := hlip 0 (by simp) 0 (by simp) 1 (by simp) 0 (by simp)
  norm_num at this
  linarith [abs_nonneg (h 0 0 - h 1 0)]
lemma div_mem {u p : ℕ} (hu : u ∈ range (p + 1)) : (u : ℝ) / p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mem_range] at hu
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos p with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast (by omega : u ≤ p)
lemma deriv_bound (h : ℝ → ℝ → ℝ) (lam : ℝ)
    (hlip : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ a' ∈ Set.Icc (0 : ℝ) 1,
      ∀ b' ∈ Set.Icc (0 : ℝ) 1, |h a b - h a' b'| ≤ lam * (|a - a'| + |b - b'|))
    (p : ℕ) (hp : 1 ≤ p) (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |deriv (fun a' => bern p h a' b) a| ≤ lam := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  set H : ℕ → ℝ := fun u => ∑ v ∈ range (n + 1 + 1), B (n + 1) v b * h ((u : ℝ) / ↑(n + 1)) ((v : ℝ) / ↑(n + 1))
    with hH
  set P : ℝ[X] := ∑ u ∈ range (n + 1 + 1), C (H u) * bernsteinPolynomial ℝ (n + 1) u with hP
  have hfun : (fun a' => bern (n + 1) h a' b) = fun a' => P.eval a' := by
    funext a'
    rw [bern_eq, hP, eval_finsetSum]
    refine sum_congr rfl fun u _ => ?_
    rw [eval_mul, eval_C, hH, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    simp only [B]; ring
  rw [hfun, Polynomial.deriv, hP, derivative_sum, eval_finsetSum]
  simp only [derivative_C_mul, eval_mul, eval_C]
  have hD0 : (derivative (bernsteinPolynomial ℝ (n + 1) 0)).eval a = -((n : ℝ) + 1) * B n 0 a := by
    rw [bernsteinPolynomial.derivative_zero]; simp [B]
  have hDs : ∀ ν, (derivative (bernsteinPolynomial ℝ (n + 1) (ν + 1))).eval a =
      ((n : ℝ) + 1) * (B n ν a - B n (ν + 1) a) := by
    intro ν; rw [bernsteinPolynomial.derivative_succ]; simp [B]
  have key : ∑ u ∈ range (n + 1 + 1), H u * (derivative (bernsteinPolynomial ℝ (n + 1) u)).eval a =
      ((n : ℝ) + 1) * ∑ ν ∈ range (n + 1), B n ν a * (H (ν + 1) - H ν) := by
    rw [sum_range_succ', hD0]
    simp only [hDs]
    have hz : B n (n + 1) a = 0 := by simp [B, bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self n)]
    have t1 : ∑ ν ∈ range (n + 1), B n ν a * H ν =
        ∑ ν ∈ range (n + 1), B n (ν + 1) a * H (ν + 1) + B n 0 a * H 0 := by
      rw [← sum_range_succ' (fun ν => B n ν a * H ν) (n + 1), sum_range_succ (fun ν => B n ν a * H ν) (n + 1),
        hz, zero_mul, add_zero]
    have t2 : ∑ ν ∈ range (n + 1), B n ν a * (H (ν + 1) - H ν) =
        ∑ ν ∈ range (n + 1), B n ν a * H (ν + 1) - ∑ ν ∈ range (n + 1), B n ν a * H ν := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [t2, t1]
    have t3 : ∑ ν ∈ range (n + 1), H (ν + 1) * (((n : ℝ) + 1) * (B n ν a - B n (ν + 1) a)) =
        ((n : ℝ) + 1) * (∑ ν ∈ range (n + 1), B n ν a * H (ν + 1) -
          ∑ ν ∈ range (n + 1), B n (ν + 1) a * H (ν + 1)) := by
      rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [t3]; ring
  rw [key]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiff : ∀ ν ∈ range (n + 1), |H (ν + 1) - H ν| ≤ lam / ((n : ℝ) + 1) := by
    intro ν hν
    rw [hH]
    simp only
    rw [← sum_sub_distrib]
    calc |∑ v ∈ range (n + 1 + 1), (B (n + 1) v b * h (((ν + 1 : ℕ) : ℝ) / ↑(n + 1)) ((v : ℝ) / ↑(n + 1)) -
            B (n + 1) v b * h ((ν : ℝ) / ↑(n + 1)) ((v : ℝ) / ↑(n + 1)))|
        ≤ ∑ v ∈ range (n + 1 + 1), |B (n + 1) v b * h (((ν + 1 : ℕ) : ℝ) / ↑(n + 1)) ((v : ℝ) / ↑(n + 1)) -
            B (n + 1) v b * h ((ν : ℝ) / ↑(n + 1)) ((v : ℝ) / ↑(n + 1))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ range (n + 1 + 1), B (n + 1) v b * (lam / ((n : ℝ) + 1)) := by
          refine sum_le_sum fun v hv => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (B_nonneg _ _ hb)]
          refine mul_le_mul_of_nonneg_left ?_ (B_nonneg _ _ hb)
          have hν1 : ν + 1 ∈ range (n + 1 + 1) := by rw [mem_range] at hν ⊢; omega
          have hν2 : ν ∈ range (n + 1 + 1) := by rw [mem_range] at hν ⊢; omega
          refine (hlip _ (div_mem hν1) _ (div_mem hv) _ (div_mem hν2) _ (div_mem hv)).trans (le_of_eq ?_)
          push_cast
          rw [sub_self, abs_zero, add_zero, show ((ν : ℝ) + 1) / ((n : ℝ) + 1) - (ν : ℝ) / ((n : ℝ) + 1) =
            1 / ((n : ℝ) + 1) by field_simp; ring, abs_of_pos (by positivity)]
          ring
      _ = lam / ((n : ℝ) + 1) := by rw [← sum_mul, B_sum, one_mul]
  rw [abs_mul, abs_of_pos hn]
  calc ((n : ℝ) + 1) * |∑ ν ∈ range (n + 1), B n ν a * (H (ν + 1) - H ν)|
      ≤ ((n : ℝ) + 1) * ∑ ν ∈ range (n + 1), B n ν a * (lam / ((n : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν hν => ?_)) hn.le
        rw [abs_mul, abs_of_nonneg (B_nonneg _ _ ha)]
        exact mul_le_mul_of_nonneg_left (hdiff ν hν) (B_nonneg _ _ ha)
    _ = lam := by rw [← sum_mul, B_sum, one_mul]; field_simp
lemma bern_swap (p : ℕ) (h : ℝ → ℝ → ℝ) (a b : ℝ) : bern p h a b = bern p (fun x y => h y x) b a := by
  rw [bern_eq, bern_eq, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma poly_form (p : ℕ) (h : ℝ → ℝ → ℝ) : ∃ c : ℕ → ℕ → ℝ, ∀ a b : ℝ, bern p h a b =
      ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (p + 1), c u v * a ^ u * b ^ v := by
  have hdeg : ∀ ν, (bernsteinPolynomial ℝ p ν).natDegree < p + 1 := by
    intro ν
    rcases Nat.lt_or_ge p ν with h | h
    · rw [bernsteinPolynomial.eq_zero_of_lt ℝ h]; simp
    unfold bernsteinPolynomial
    have h2 : ((1 : ℝ[X]) - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have : ((p.choose ν : ℝ[X]) * X ^ ν * (1 - X) ^ (p - ν)).natDegree ≤ 0 + ν * 1 + (p - ν) * 1 :=
      natDegree_mul_le_of_le (natDegree_mul_le_of_le (by simp) (natDegree_pow_le_of_le _ natDegree_X_le))
        (natDegree_pow_le_of_le _ h2)
    omega
  set α : ℕ → ℕ → ℝ := fun ν i => (bernsteinPolynomial ℝ p ν).coeff i
  refine ⟨fun i k => ∑ u ∈ range (p + 1), ∑ v ∈ range (p + 1), α u i * α v k * h ((u : ℝ) / p) ((v : ℝ) / p), ?_⟩
  intro a b
  rw [bern_eq]
  have hB : ∀ ν (x : ℝ), B p ν x = ∑ i ∈ range (p + 1), α ν i * x ^ i := by
    intro ν x; simp only [B, α]; exact eval_eq_sum_range' (hdeg ν) x
  simp only [hB, sum_mul, mul_sum]
  calc ∑ u ∈ range (p + 1), ∑ v ∈ range (p + 1), ∑ k ∈ range (p + 1), ∑ i ∈ range (p + 1), α u i * a ^ i * (α v k * b ^ k) * h ((u : ℝ) / p) ((v : ℝ) / p)
      = ∑ u ∈ range (p + 1), ∑ v ∈ range (p + 1), ∑ i ∈ range (p + 1), ∑ k ∈ range (p + 1), α u i * a ^ i * (α v k * b ^ k) * h ((u : ℝ) / p) ((v : ℝ) / p) :=
        sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_comm
    _ = ∑ u ∈ range (p + 1), ∑ i ∈ range (p + 1), ∑ v ∈ range (p + 1), ∑ k ∈ range (p + 1), α u i * a ^ i * (α v k * b ^ k) * h ((u : ℝ) / p) ((v : ℝ) / p) := sum_congr rfl fun u _ => sum_comm
    _ = ∑ i ∈ range (p + 1), ∑ u ∈ range (p + 1), ∑ v ∈ range (p + 1), ∑ k ∈ range (p + 1), α u i * a ^ i * (α v k * b ^ k) * h ((u : ℝ) / p) ((v : ℝ) / p) := sum_comm
    _ = ∑ i ∈ range (p + 1), ∑ u ∈ range (p + 1), ∑ k ∈ range (p + 1), ∑ v ∈ range (p + 1), α u i * a ^ i * (α v k * b ^ k) * h ((u : ℝ) / p) ((v : ℝ) / p) :=
        sum_congr rfl fun i _ => sum_congr rfl fun u _ => sum_comm
    _ = ∑ i ∈ range (p + 1), ∑ k ∈ range (p + 1), ∑ u ∈ range (p + 1), ∑ v ∈ range (p + 1), α u i * a ^ i * (α v k * b ^ k) * h ((u : ℝ) / p) ((v : ℝ) / p) := sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun k _ => sum_congr rfl fun u _ =>
        sum_congr rfl fun v _ => by ring
end CEPolytopeHard.C41
namespace CEPolytopeHard.C41
open CEPolytopeHard Finset
theorem c41 (h : ℝ → ℝ → ℝ) (lam : ℝ)
    (hrange : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, h a b ∈ Set.Icc (0 : ℝ) 1)
    (hlip : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ a' ∈ Set.Icc (0 : ℝ) 1,
      ∀ b' ∈ Set.Icc (0 : ℝ) 1, |h a b - h a' b'| ≤ lam * (|a - a'| + |b - b'|))
    (p : ℕ) (hp : 1 ≤ p) :
    (∃ c : ℕ → ℕ → ℝ, ∀ a b : ℝ, bern p h a b =
      ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (p + 1), c u v * a ^ u * b ^ v) ∧
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ bern p h a b ∧ bern p h a b ≤ 1 ∧ |bern p h a b - h a b| ≤ lam / Real.sqrt p ∧
      |deriv (fun a' => bern p h a' b) a| ≤ lam ∧ |deriv (fun b' => bern p h a b') b| ≤ lam := by
  refine ⟨poly_form p h, fun a ha b hb => ?_⟩
  have hl0 := lam_nonneg h lam hlip
  have hw : ∀ u ∈ range (p + 1), ∀ v ∈ range (p + 1), 0 ≤ B p u a * B p v b :=
    fun u _ v _ => mul_nonneg (B_nonneg _ _ ha) (B_nonneg _ _ hb)
  have hsum : ∑ u ∈ range (p + 1), ∑ v ∈ range (p + 1), B p u a * B p v b = 1 := by
    simp only [← mul_sum, B_sum, mul_one]
  have hval : ∀ u ∈ range (p + 1), ∀ v ∈ range (p + 1), h ((u : ℝ) / p) ((v : ℝ) / p) ∈ Set.Icc (0 : ℝ) 1 :=
    fun u hu v hv => hrange _ (div_mem hu) _ (div_mem hv)
  refine ⟨?_, ?_, ?_, deriv_bound h lam hlip p hp a b ha hb, ?_⟩
  · rw [bern_eq]
    exact sum_nonneg fun u hu => sum_nonneg fun v hv => mul_nonneg (hw u hu v hv) (hval u hu v hv).1
  · rw [bern_eq, ← hsum]
    exact sum_le_sum fun u hu => sum_le_sum fun v hv =>
      mul_le_of_le_one_right (hw u hu v hv) (hval u hu v hv).2
  · have e : bern p h a b - h a b = ∑ u ∈ range (p + 1), ∑ v ∈ range (p + 1),
        B p u a * B p v b * (h ((u : ℝ) / p) ((v : ℝ) / p) - h a b) := by
      have : h a b = ∑ u ∈ range (p + 1), ∑ v ∈ range (p + 1), B p u a * B p v b * h a b := by
        simp only [← sum_mul, hsum, one_mul]
      rw [bern_eq]; conv_lhs => rw [this]
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun u _ => by rw [← sum_sub_distrib]; exact sum_congr rfl fun v _ => by ring
    rw [e]
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    calc |∑ u ∈ range (p + 1), ∑ v ∈ range (p + 1), B p u a * B p v b * (h ((u : ℝ) / p) ((v : ℝ) / p) - h a b)|
        ≤ ∑ u ∈ range (p + 1), ∑ v ∈ range (p + 1),
            B p u a * B p v b * (lam * (|(u : ℝ) / p - a| + |(v : ℝ) / p - b|)) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
          rw [abs_mul, abs_of_nonneg (hw u hu v hv)]
          exact mul_le_mul_of_nonneg_left (hlip _ (div_mem hu) _ (div_mem hv) _ ha _ hb) (hw u hu v hv)
      _ = lam * (∑ u ∈ range (p + 1), B p u a * |(u : ℝ) / p - a|) +
            lam * (∑ v ∈ range (p + 1), B p v b * |(v : ℝ) / p - b|) := by
          have e1 : ∀ u ∈ range (p + 1), ∑ v ∈ range (p + 1),
              B p u a * B p v b * (lam * (|(u : ℝ) / p - a| + |(v : ℝ) / p - b|)) =
              lam * (B p u a * |(u : ℝ) / p - a|) + lam * B p u a * ∑ v ∈ range (p + 1), B p v b * |(v : ℝ) / p - b| := by
            intro u _
            have : ∑ v ∈ range (p + 1), B p u a * B p v b * (lam * (|(u : ℝ) / p - a| + |(v : ℝ) / p - b|)) =
                ∑ v ∈ range (p + 1), (lam * (B p u a * |(u : ℝ) / p - a|) * B p v b +
                  lam * B p u a * (B p v b * |(v : ℝ) / p - b|)) := sum_congr rfl fun v _ => by ring
            rw [this, sum_add_distrib, ← mul_sum, ← mul_sum, B_sum, mul_one]
          rw [sum_congr rfl e1, sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, B_sum, mul_one]
      _ ≤ lam * (1 / (2 * Real.sqrt p)) + lam * (1 / (2 * Real.sqrt p)) := by
          gcongr
          · exact mean_abs p hp ha
          · exact mean_abs p hp hb
      _ = lam / Real.sqrt p := by field_simp; ring
  · have hlip' : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ a' ∈ Set.Icc (0 : ℝ) 1,
        ∀ b' ∈ Set.Icc (0 : ℝ) 1, |(fun x y => h y x) a b - (fun x y => h y x) a' b'| ≤ lam * (|a - a'| + |b - b'|) := by
      intro a ha b hb a' ha' b' hb'
      simpa [add_comm] using hlip b hb a ha b' hb' a' ha'
    have : (fun b' => bern p h a b') = fun b' => bern p (fun x y => h y x) b' a := by
      funext b'; exact bern_swap p h a b'
    rw [this]
    exact deriv_bound _ lam hlip' p hp b a hb ha
end CEPolytopeHard.C41
open CEPolytopeHard in
theorem solution (h : ℝ → ℝ → ℝ) (lam : ℝ)
    (hrange : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, h a b ∈ Set.Icc (0 : ℝ) 1)
    (hlip : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ a' ∈ Set.Icc (0 : ℝ) 1,
      ∀ b' ∈ Set.Icc (0 : ℝ) 1, |h a b - h a' b'| ≤ lam * (|a - a'| + |b - b'|))
    (p : ℕ) (hp : 1 ≤ p) :
    (∃ c : ℕ → ℕ → ℝ, ∀ a b : ℝ, bern p h a b =
      ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (p + 1), c u v * a ^ u * b ^ v) ∧
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ bern p h a b ∧ bern p h a b ≤ 1 ∧ |bern p h a b - h a b| ≤ lam / Real.sqrt p ∧
      |deriv (fun a' => bern p h a' b) a| ≤ lam ∧ |deriv (fun b' => bern p h a b') b| ≤ lam :=
  CEPolytopeHard.C41.c41 h lam hrange hlip p hp
