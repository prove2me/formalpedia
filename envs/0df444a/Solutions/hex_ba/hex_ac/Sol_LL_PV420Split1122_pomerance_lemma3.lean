-- Prove2me | solution 1 for LL_PV420Split1122.pomerance_lemma3
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-28T06:45:45.768917+00:00
-- url     : https://prove2.me/submissions/8c3bc5ac-95b8-413a-9ad5-10dcb22affa8

import Mathlib

open Real Finset

namespace Sol_LL_PV420Split1122_pom

open Complex (I)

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

/-! ### Fourier series of |sin| and pomerance_lemma3 -/

instance factPiPos : Fact (0 < π) := ⟨Real.pi_pos⟩

def gS (u : ℝ) : ℂ := ((|Real.sin u| : ℝ) : ℂ)

def FS : C(AddCircle π, ℂ) :=
  ⟨AddCircle.liftIco π 0 gS, AddCircle.liftIco_continuous (by simp [gS, Real.sin_pi])
    (Complex.continuous_ofReal.comp (continuous_abs.comp Real.continuous_sin)).continuousOn⟩

def cc (n : ℤ) : ℝ := 2 / (π * (1 - 4 * (n : ℝ) ^ 2))

lemma int_ne1 (n : ℤ) : (1 - 2 * (n : ℂ)) ≠ 0 := by
  have h : (1 - 2 * n : ℤ) ≠ 0 := by omega
  have : ((1 - 2 * n : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h
  push_cast at this; exact this

lemma int_ne2 (n : ℤ) : (1 + 2 * (n : ℂ)) ≠ 0 := by
  have h : (1 + 2 * n : ℤ) ≠ 0 := by omega
  have : ((1 + 2 * n : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h
  push_cast at this; exact this

lemma hasDerivAt_cexp_lin (c : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (c * x)) (c * Complex.exp (c * x)) x := by
  have h := ((hasDerivAt_id x).ofReal_comp.const_mul c).cexp
  refine h.congr_deriv ?_
  simp; ring

lemma integral_sin_exp (n : ℤ) :
    ∫ x in (0 : ℝ)..π, Complex.exp (-(2 * (n : ℂ)) * I * x) * (Real.sin x : ℂ) =
      2 / (1 - 4 * (n : ℂ) ^ 2) := by
  have h1 := int_ne1 n
  have h2 := int_ne2 n
  set Fa : ℝ → ℂ := fun x => -(1 / 2) * (Complex.exp ((1 - 2 * (n : ℂ)) * I * x) / (1 - 2 * n) +
      Complex.exp (-(1 + 2 * (n : ℂ)) * I * x) / (1 + 2 * n)) with hFa
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) π, HasDerivAt Fa
      (Complex.exp (-(2 * (n : ℂ)) * I * x) * (Real.sin x : ℂ)) x := by
    intro x _
    have d1 := hasDerivAt_cexp_lin ((1 - 2 * (n : ℂ)) * I) x
    have d2 := hasDerivAt_cexp_lin (-(1 + 2 * (n : ℂ)) * I) x
    have := ((d1.div_const (1 - 2 * (n : ℂ))).add (d2.div_const (1 + 2 * (n : ℂ)))).const_mul (-(1 / 2 : ℂ))
    refine this.congr_deriv ?_
    rw [Complex.ofReal_sin, Complex.sin]
    have e1 : Complex.exp ((1 - 2 * (n : ℂ)) * I * x) =
        Complex.exp (-(2 * (n : ℂ)) * I * x) * Complex.exp (x * I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have e2 : Complex.exp (-(1 + 2 * (n : ℂ)) * I * x) =
        Complex.exp (-(2 * (n : ℂ)) * I * x) * Complex.exp (-x * I) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [e1, e2]
    field_simp
    ring_nf
  have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (-(2 * (n : ℂ)) * I * x) * (Real.sin x : ℂ))
      MeasureTheory.volume 0 π := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have ep1 : Complex.exp ((1 - 2 * (n : ℂ)) * I * (π : ℝ)) = -1 := by
    have : (1 - 2 * (n : ℂ)) * I * (π : ℝ) = π * I + ((-n : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]; ring
  have ep2 : Complex.exp (-(1 + 2 * (n : ℂ)) * I * (π : ℝ)) = -1 := by
    have : -(1 + 2 * (n : ℂ)) * I * (π : ℝ) = -(π * I) + ((-n : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]
    norm_num
  simp only [hFa, ep1, ep2, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have h3 : (1 - 4 * (n : ℂ) ^ 2) = (1 - 2 * n) * (1 + 2 * n) := by ring
  rw [h3]
  field_simp
  ring

lemma FS_coeff (n : ℤ) : fourierCoeff FS n = ((cc n : ℝ) : ℂ) := by
  show fourierCoeff (AddCircle.liftIco π 0 gS) n = _
  rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
  simp only [fourier_coe_apply, zero_add, sub_zero, smul_eq_mul]
  have hcongr : ∫ x in (0 : ℝ)..π, Complex.exp (2 * π * I * ((-n : ℤ) : ℂ) * x / π) * gS x =
      ∫ x in (0 : ℝ)..π, Complex.exp (-(2 * (n : ℂ)) * I * x) * (Real.sin x : ℂ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le Real.pi_pos.le] at hx
    simp only [gS]
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]
    congr 2
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  rw [hcongr, integral_sin_exp]
  unfold cc
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h3 : (1 - 4 * (n : ℂ) ^ 2) ≠ 0 := by
    rw [show (1 - 4 * (n : ℂ) ^ 2) = (1 - 2 * n) * (1 + 2 * n) by ring]
    exact mul_ne_zero (int_ne1 n) (int_ne2 n)
  rw [Complex.real_smul]
  push_cast
  field_simp

lemma cc_abs_le {n : ℤ} (hn : n ≠ 0) : |cc n| ≤ 1 / (n : ℝ) ^ 2 := by
  unfold cc
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ n ^ 2 := by nlinarith [sq_nonneg n, Int.one_le_abs hn, sq_abs n]
    exact_mod_cast this
  have hp := Real.pi_gt_three
  have hneg : π * (1 - 4 * (n : ℝ) ^ 2) < 0 := by nlinarith
  rw [abs_div, abs_of_neg hneg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

lemma cc_summable : Summable cc :=
  Summable.of_norm_bounded_eventually (g := fun n : ℤ => 1 / (n : ℝ) ^ 2)
    (Real.summable_one_div_int_pow.mpr one_lt_two)
    ((Filter.eventually_cofinite_ne 0).mono fun n hn => by
      rw [Real.norm_eq_abs]; exact cc_abs_le hn)

lemma FS_apply (u : ℝ) : FS (u : AddCircle π) = gS u := by
  have hk := toIcoMod_add_toIcoDiv_zsmul Real.pi_pos 0 u
  have hmem := toIcoMod_mem_Ico Real.pi_pos 0 u
  generalize toIcoMod Real.pi_pos 0 u = u' at hk hmem
  generalize toIcoDiv Real.pi_pos 0 u = k at hk
  subst hk
  have hcoe : ((u' + k • π : ℝ) : AddCircle π) = (u' : AddCircle π) := by
    rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  rw [hcoe]
  show AddCircle.liftIco π 0 gS u' = gS (u' + k • π)
  rw [AddCircle.liftIco_coe_apply hmem]
  simp only [gS]
  congr 1
  rw [zsmul_eq_mul, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
    one_mul]

lemma abs_sin_series (u : ℝ) :
    HasSum (fun i : ℤ => cc i * Real.cos (2 * i * u)) |Real.sin u| := by
  have hsum : Summable (fourierCoeff FS) := by
    have : fourierCoeff FS = fun n => ((cc n : ℝ) : ℂ) := funext FS_coeff
    rw [this]; exact Complex.summable_ofReal.mpr cc_summable
  have h := has_pointwise_sum_fourier_series_of_summable hsum (u : AddCircle π)
  rw [FS_apply] at h
  have hre := Complex.hasSum_re h
  convert hre using 1
  · funext i
    rw [FS_coeff, fourier_coe_apply, smul_eq_mul]
    have : 2 * π * I * (i : ℂ) * (u : ℂ) / (π : ℂ) = ((2 * i * u : ℝ) : ℂ) * I := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp
    rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · simp [gS]

theorem pomerance_lemma3 (x : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Icc 1 n, |Real.sin (j * x)| / j <
      2 / π * Real.log n + 2 / π * (eulerMascheroniConstant + Real.log 2 + 3 / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set L : ℝ := Real.log 2 + 2 / (n + 1) with hL
  set H : ℝ := ∑ j ∈ Icc 1 n, (1 : ℝ) / j with hH
  have hsum : HasSum (fun i : ℤ => ∑ j ∈ Icc 1 n, cc i * Real.cos (2 * i * (j * x)) / j)
      (∑ j ∈ Icc 1 n, |Real.sin (j * x)| / j) :=
    hasSum_sum (fun j _ => (abs_sin_series (j * x)).div_const (j : ℝ))
  have hterm : ∀ i : ℤ, ∑ j ∈ Icc 1 n, cc i * Real.cos (2 * i * (j * x)) / j = cc i * S n (2 * i * x) := by
    intro i
    unfold S
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (2 : ℝ) * i * (j * x) = j * (2 * i * x) by ring]
    ring
  have hcc0 : HasSum cc 0 := by
    have := abs_sin_series 0
    simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, abs_zero] at this
    exact this
  have hm := (hcc0.mul_left (-L)).add (hasSum_ite_eq (0 : ℤ) (cc 0 * (H + L)))
  have hle := hasSum_le (fun i => ?_) hsum hm
  · have hcc00 : cc 0 = 2 / π := by unfold cc; simp
    rw [mul_zero, zero_add, hcc00] at hle
    have hHb := harmonic_bound n hn
    have h3 : 2 / ((n : ℝ) + 1) ≤ 2 / n := div_le_div_of_nonneg_left (by norm_num) hn0 (by linarith)
    have hpi : 0 < 2 / π := by positivity
    have : H + L < Real.log n + (eulerMascheroniConstant + Real.log 2 + 3 / n) := by
      have h4 : 1 / (n : ℝ) + 2 / n = 3 / n := by ring
      rw [hL]; linarith
    nlinarith
  · rw [hterm]
    by_cases hi : i = 0
    · subst hi
      have hS0 : S n (2 * ((0 : ℤ) : ℝ) * x) = H := by
        unfold S; rw [hH]; apply Finset.sum_congr rfl; intro j _; simp
      rw [hS0, if_pos rfl]
      linarith
    · rw [if_neg hi, add_zero]
      have hcc : cc i ≤ 0 := by
        unfold cc
        have hn2 : (1 : ℝ) ≤ (i : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ i ^ 2 := by nlinarith [sq_nonneg i, Int.one_le_abs hi, sq_abs i]
          exact_mod_cast this
        apply div_nonpos_of_nonneg_of_nonpos (by norm_num)
        nlinarith [Real.pi_pos]
      have hS := cos_sum_lower (2 * i * x) n hn
      have := mul_le_mul_of_nonpos_left hS hcc
      linarith

end

end Sol_LL_PV420Split1122_pom

theorem solution (x : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Icc 1 n, |sin (j * x)| / j <
      2 / π * log n + 2 / π * (eulerMascheroniConstant + log 2 + 3 / n) := Sol_LL_PV420Split1122_pom.pomerance_lemma3 x n hn
