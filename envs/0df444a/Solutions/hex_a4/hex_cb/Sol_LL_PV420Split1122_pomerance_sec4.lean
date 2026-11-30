-- Prove2me | solution 1 for LL_PV420Split1122.pomerance_sec4
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-28T06:34:02.71819+00:00
-- url     : https://prove2.me/submissions/8c344dec-e526-4a31-87f2-0139e7271b48

import Mathlib

open Real Finset

namespace Sol_LL_PV420Split1122_pom

noncomputable section

/-- The cosine sum `S_n(θ) = ∑_{m ≤ n} cos(mθ)/m`. -/
def S (n : ℕ) (θ : ℝ) : ℝ := ∑ m ∈ Icc 1 n, Real.cos (m * θ) / m

lemma key_id (θ t : ℝ) (n : ℕ) :
    (1 - 2 * t * Real.cos θ + t ^ 2) * ∑ m ∈ Icc 1 n, t ^ (m - 1) * Real.cos (m * θ) =
      (Real.cos θ - t) - t ^ n * (Real.cos ((n + 1) * θ) - t * Real.cos (n * θ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih, Nat.add_sub_cancel]
    push_cast
    have h1 : Real.cos (((n : ℝ) + 1 + 1) * θ) =
        Real.cos (((n : ℝ) + 1) * θ) * Real.cos θ - Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ := by
      rw [← Real.cos_add]; ring_nf
    have h2 : Real.cos ((n : ℝ) * θ) =
        Real.cos (((n : ℝ) + 1) * θ) * Real.cos θ + Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ := by
      rw [← Real.cos_sub]; ring_nf
    linear_combination (t ^ (n + 1)) * (h1 + h2)

lemma w_sq_le (θ t : ℝ) (n : ℕ) :
    (Real.cos ((n + 1) * θ) - t * Real.cos (n * θ)) ^ 2 ≤ 1 - 2 * t * Real.cos θ + t ^ 2 := by
  have hc : Real.cos θ = Real.cos ((n + 1) * θ) * Real.cos (n * θ) +
      Real.sin ((n + 1) * θ) * Real.sin (n * θ) := by
    rw [← Real.cos_sub]; ring_nf
  have e1 := Real.sin_sq_add_cos_sq (((n : ℝ) + 1) * θ)
  have e2 := Real.sin_sq_add_cos_sq ((n : ℝ) * θ)
  have key : 1 - 2 * t * Real.cos θ + t ^ 2 - (Real.cos ((n + 1) * θ) - t * Real.cos (n * θ)) ^ 2 =
      (Real.sin ((n + 1) * θ) - t * Real.sin (n * θ)) ^ 2 := by
    rw [hc]; linear_combination (-1 : ℝ) * e1 + (-(t ^ 2)) * e2
  nlinarith [sq_nonneg (Real.sin ((n + 1) * θ) - t * Real.sin (n * θ))]

/-- The monotonicity argument. -/
lemma core (θ B : ℝ) (n : ℕ) (hn : 1 ≤ n) (hB : 0 ≤ B)
    (hQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - 2 * t * Real.cos θ + t ^ 2)
    (hBQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ B ^ 2 * (1 - 2 * t * Real.cos θ + t ^ 2)) :
    -(Real.log (2 - 2 * Real.cos θ)) / 2 - B / (n + 1) ≤ S n θ := by
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  set Φ : ℝ → ℝ := fun t => (∑ m ∈ Icc 1 n, t ^ m * (Real.cos (m * θ) / m)) +
      Real.log (1 - 2 * t * Real.cos θ + t ^ 2) / 2 + B * t ^ (n + 1) / (n + 1) with hΦ
  set Φ' : ℝ → ℝ := fun t => (∑ m ∈ Icc 1 n, t ^ (m - 1) * Real.cos (m * θ)) +
      (t - Real.cos θ) / (1 - 2 * t * Real.cos θ + t ^ 2) + B * t ^ n with hΦ'
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => ∑ m ∈ Icc 1 n, t ^ m * (Real.cos (m * θ) / m))
        (∑ m ∈ Icc 1 n, t ^ (m - 1) * Real.cos (m * θ)) t := by
      have := HasDerivAt.fun_sum (u := Icc 1 n) (A := fun m t => t ^ m * (Real.cos (m * θ) / m))
        (A' := fun m => (m : ℝ) * t ^ (m - 1) * (Real.cos (m * θ) / m))
        (fun m _ => (hasDerivAt_pow m t).mul_const _)
      refine this.congr_deriv (Finset.sum_congr rfl fun m hm => ?_)
      have hm0 : (m : ℝ) ≠ 0 := by
        simp only [mem_Icc] at hm; exact_mod_cast (by omega : m ≠ 0)
      field_simp
    have hq : HasDerivAt (fun t => 1 - 2 * t * Real.cos θ + t ^ 2) (-2 * Real.cos θ + 2 * t) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).sub
        (((hasDerivAt_id' t).const_mul 2).mul_const (Real.cos θ))).add (hasDerivAt_pow 2 t)
      refine this.congr_deriv ?_
      push_cast; ring
    have h2 := (hq.log (hQ t ht).ne').div_const 2
    have h3 : HasDerivAt (fun t => B * t ^ (n + 1) / (n + 1)) (B * t ^ n) t := by
      have := ((hasDerivAt_pow (n + 1) t).const_mul B).div_const ((n : ℝ) + 1)
      refine this.congr_deriv ?_
      rw [Nat.add_sub_cancel]; push_cast; field_simp
    have := (h1.add h2).add h3
    refine this.congr_deriv ?_
    simp only [hΦ']
    have e : (-2 * Real.cos θ + 2 * t) / (1 - 2 * t * Real.cos θ + t ^ 2) / 2 =
        (t - Real.cos θ) / (1 - 2 * t * Real.cos θ + t ^ 2) := by ring
    rw [e]
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Φ' t := by
    intro t ht
    have hQt := hQ t ht
    have hsum : ∑ m ∈ Icc 1 n, t ^ (m - 1) * Real.cos (m * θ) =
        ((Real.cos θ - t) - t ^ n * (Real.cos ((n + 1) * θ) - t * Real.cos (n * θ))) /
          (1 - 2 * t * Real.cos θ + t ^ 2) := by
      rw [eq_div_iff hQt.ne', mul_comm]; exact key_id θ t n
    have e : Φ' t = t ^ n * (B * (1 - 2 * t * Real.cos θ + t ^ 2) -
        (Real.cos ((n + 1) * θ) - t * Real.cos (n * θ))) / (1 - 2 * t * Real.cos θ + t ^ 2) := by
      simp only [hΦ']; rw [hsum]
      generalize hQd : 1 - 2 * t * Real.cos θ + t ^ 2 = Q at hQt ⊢
      have hQne : Q ≠ 0 := hQt.ne'
      field_simp
      ring
    rw [e]
    have hw := w_sq_le θ t n
    have hb := hBQ t ht
    have hBQ0 : 0 ≤ B * (1 - 2 * t * Real.cos θ + t ^ 2) := mul_nonneg hB hQt.le
    have hle : Real.cos ((n + 1) * θ) - t * Real.cos (n * θ) ≤ B * (1 - 2 * t * Real.cos θ + t ^ 2) := by
      by_contra hc
      push_neg at hc
      have h1 := mul_self_lt_mul_self hBQ0 hc
      nlinarith [mul_le_mul_of_nonneg_right hb hQt.le]
    apply div_nonneg _ hQt.le
    exact mul_nonneg (pow_nonneg ht.1 n) (by linarith)
  have hmono : MonotoneOn Φ (Set.Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hpos t (interior_subset ht))
  have hle := hmono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have h0 : Φ 0 = 0 := by
    simp only [hΦ]
    rw [Finset.sum_eq_zero (fun m hm => by
      simp only [mem_Icc] at hm; rw [zero_pow (by omega), zero_mul])]
    simp
  have h1 : Φ 1 = S n θ + Real.log (2 - 2 * Real.cos θ) / 2 + B / (n + 1) := by
    simp only [hΦ, S, one_pow, one_mul, mul_one]
    rw [show (1 : ℝ) - 2 * Real.cos θ + 1 = 2 - 2 * Real.cos θ by ring]
  rw [h0, h1] at hle
  linarith

lemma caseA {θ : ℝ} (h1 : π / 6 ≤ θ) (h2 : θ ≤ π) (n : ℕ) (hn : 1 ≤ n) :
    -Real.log 2 - 2 / (n + 1) ≤ S n θ := by
  have hQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 / 4 ≤ 1 - 2 * t * Real.cos θ + t ^ 2 := by
    intro t ht
    have e := Real.sin_sq_add_cos_sq θ
    rcases le_or_gt θ (π / 2) with h | h
    · have hs : 1 / 2 ≤ Real.sin θ := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h h1
      nlinarith [sq_nonneg (t - Real.cos θ)]
    · have hc : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith [Real.pi_pos])
      nlinarith [ht.1]
  have hc := core θ 2 n hn (by norm_num) (fun t ht => by linarith [hQ t ht])
    (fun t ht => by nlinarith [hQ t ht])
  have hpos : 0 < 2 - 2 * Real.cos θ := by
    have := hQ 1 (Set.right_mem_Icc.2 zero_le_one); linarith
  have hle : Real.log (2 - 2 * Real.cos θ) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    apply Real.log_le_log hpos
    have := Real.neg_one_le_cos θ
    norm_num; linarith
  linarith

lemma caseB {θ : ℝ} (h0 : 0 ≤ θ) (n : ℕ) (hn : 1 ≤ n) (h1 : θ ≤ π / (2 * n)) :
    -Real.log 2 - 2 / (n + 1) ≤ S n θ := by
  have hS : 0 ≤ S n θ := by
    apply Finset.sum_nonneg
    intro m hm
    simp only [mem_Icc] at hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm.2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    apply div_nonneg _ hm0.le
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · nlinarith [Real.pi_pos]
    · have : (m : ℝ) * θ ≤ n * (π / (2 * n)) := mul_le_mul hmn h1 h0 hn0.le
      have e : (n : ℝ) * (π / (2 * n)) = π / 2 := by field_simp
      linarith
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have : (0 : ℝ) ≤ 2 / (n + 1) := by positivity
  linarith

lemma caseC {θ : ℝ} (n : ℕ) (hn : 1 ≤ n) (h1 : π / (2 * n) ≤ θ) (h2 : θ ≤ π / 6) :
    -Real.log 2 - 2 / (n + 1) ≤ S n θ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) h1
  have hsin : 1 / n ≤ Real.sin θ := by
    have := Real.mul_le_sin hθ0.le (by linarith [Real.pi_pos])
    have h3 : 1 / (n : ℝ) ≤ 2 / π * θ := by
      rw [div_le_iff₀ hn0]
      have : π / (2 * n) * n = π / 2 := by field_simp
      have hp := Real.pi_pos
      calc (1 : ℝ) = 2 / π * (π / (2 * n) * n) := by field_simp
        _ ≤ 2 / π * θ * n := by
          rw [← mul_assoc]; apply mul_le_mul_of_nonneg_right _ hn0.le
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.sin θ ^ 2 ≤ 1 - 2 * t * Real.cos θ + t ^ 2 := by
    intro t _
    have e := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (t - Real.cos θ)]
  have hs0 : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hsin
  have hc := core θ n n hn hn0.le (fun t ht => lt_of_lt_of_le (by positivity) (hQ t ht))
    (fun t ht => by
      have h := hQ t ht
      have : 1 ≤ (n : ℝ) ^ 2 * Real.sin θ ^ 2 := by
        have h5 : 1 ≤ (n : ℝ) * Real.sin θ := by
          rw [div_le_iff₀ hn0] at hsin; linarith
        nlinarith
      nlinarith [sq_nonneg (n : ℝ)])
  -- bound the logarithm
  have hpos : 0 < 2 - 2 * Real.cos θ := by
    have := hQ 1 (Set.right_mem_Icc.2 zero_le_one); nlinarith
  have hcos := Real.one_sub_sq_div_two_le_cos (x := θ)
  have hlog1 : Real.log (2 - 2 * Real.cos θ) ≤ Real.log (θ ^ 2) :=
    Real.log_le_log hpos (by linarith)
  have hlog2 : Real.log (θ ^ 2) ≤ 2 * Real.log (π / 6) := by
    rw [Real.log_pow]; push_cast
    have := Real.log_le_log hθ0 h2
    linarith
  have hpi6 : Real.log (π / 6) ≤ Real.log 2 - 1 := by
    have he := Real.exp_one_lt_d9
    have hp := Real.pi_lt_d2
    have hle : π / 6 ≤ 2 / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1)]; nlinarith [Real.pi_pos]
    have := Real.log_le_log (by positivity) hle
    rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at this
    exact this
  have hfrac : (n : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have : (0 : ℝ) ≤ 2 / (n + 1) := by positivity
  linarith

lemma cos_sum_lower_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) (n : ℕ) (hn : 1 ≤ n) :
    -Real.log 2 - 2 / (n + 1) ≤ S n θ := by
  rcases le_or_gt θ (π / (2 * n)) with h | h
  · exact caseB h0 n hn h
  rcases le_or_gt (π / 6) θ with h' | h'
  · exact caseA h' hπ n hn
  · exact caseC n hn h.le h'.le

lemma S_reduce (θ : ℝ) (n : ℕ) :
    S n θ = S n |toIcoMod Real.two_pi_pos (-π) θ| := by
  unfold S
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  have hθ0 := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-π) θ
  set φ := toIcoMod Real.two_pi_pos (-π) θ
  set k := toIcoDiv Real.two_pi_pos (-π) θ
  have hθ : θ = φ + (k : ℝ) * (2 * π) := by
    rw [zsmul_eq_mul] at hθ0
    linarith
  have e1 : (m : ℝ) * θ = m * φ + ((m * k : ℤ) : ℝ) * (2 * π) := by
    rw [hθ]; push_cast; ring
  rw [e1, Real.cos_add_int_mul_two_pi, ← Real.cos_abs ((m : ℝ) * φ), abs_mul, Nat.abs_cast]

theorem cos_sum_lower (θ : ℝ) (n : ℕ) (hn : 1 ≤ n) : -Real.log 2 - 2 / (n + 1) ≤ S n θ := by
  rw [S_reduce]
  have hm := toIcoMod_mem_Ico Real.two_pi_pos (-π) θ
  simp only [Set.mem_Ico] at hm
  apply cos_sum_lower_nonneg (abs_nonneg _) _ n hn
  rw [abs_le]; constructor <;> linarith

/-! ### pomerance_sec4 -/

lemma term_bound (a b : ℝ) :
    |Real.cos a - Real.cos b| ≤ 1 - Real.cos (a + b) / 2 - Real.cos (a - b) / 2 := by
  rw [Real.cos_sub_cos]
  set s := Real.sin ((a + b) / 2)
  set s' := Real.sin ((a - b) / 2)
  have e1 : Real.cos (a + b) = 1 - 2 * s ^ 2 := by
    rw [show a + b = 2 * ((a + b) / 2) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq ((a + b) / 2)
  have e2 : Real.cos (a - b) = 1 - 2 * s' ^ 2 := by
    rw [show a - b = 2 * ((a - b) / 2) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq ((a - b) / 2)
  rw [e1, e2, abs_le]
  constructor <;> nlinarith [sq_nonneg (s + s'), sq_nonneg (s - s')]

lemma harmonic_bound (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Icc 1 n, (1 : ℝ) / m < Real.log n + eulerMascheroniConstant + 1 / n := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  unfold Real.eulerMascheroniSeq at h
  have hH : (harmonic n : ℝ) = ∑ m ∈ Icc 1 n, (1 : ℝ) / m := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  rw [hH] at h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / n by positivity)
  rw [Real.log_div (by positivity) hn0.ne'] at hl
  have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
  rw [e] at hl
  linarith

theorem pomerance_sec4 (α β : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Icc 1 n, |Real.cos (m * α) - Real.cos (m * β)| / m <
      Real.log n + eulerMascheroniConstant + Real.log 2 + 3 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hle : ∑ m ∈ Icc 1 n, |Real.cos (m * α) - Real.cos (m * β)| / m ≤
      ∑ m ∈ Icc 1 n, (1 : ℝ) / m - S n (α + β) / 2 - S n (α - β) / 2 := by
    unfold S
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro m hm
    simp only [mem_Icc] at hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hb := term_bound (m * α) (m * β)
    rw [show (m : ℝ) * α + m * β = m * (α + β) by ring,
      show (m : ℝ) * α - m * β = m * (α - β) by ring] at hb
    have : |Real.cos (m * α) - Real.cos (m * β)| / m ≤
        (1 - Real.cos (m * (α + β)) / 2 - Real.cos (m * (α - β)) / 2) / m :=
      div_le_div_of_nonneg_right hb hm0.le
    have e : (1 - Real.cos (m * (α + β)) / 2 - Real.cos (m * (α - β)) / 2) / m =
        1 / m - Real.cos (m * (α + β)) / m / 2 - Real.cos (m * (α - β)) / m / 2 := by ring
    linarith
  have h1 := cos_sum_lower (α + β) n hn
  have h2 := cos_sum_lower (α - β) n hn
  have hH := harmonic_bound n hn
  have h3 : 2 / ((n : ℝ) + 1) ≤ 2 / n := div_le_div_of_nonneg_left (by norm_num) hn0 (by linarith)
  have h4 : 1 / (n : ℝ) + 2 / n = 3 / n := by ring
  linarith

end

end Sol_LL_PV420Split1122_pom

theorem solution (α β : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Icc 1 n, |cos (m * α) - cos (m * β)| / m <
      log n + eulerMascheroniConstant + log 2 + 3 / n := Sol_LL_PV420Split1122_pom.pomerance_sec4 α β n hn
