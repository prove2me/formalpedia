-- Prove2me | solution 1 for JezernikReineke2026.not_expander_cases
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T16:53:41.452071+00:00
-- url     : https://prove2.me/submissions/4a0118df-9c67-48dd-a8fa-e1bd21dd3be9

import Mathlib
import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
set_option autoImplicit false

open Module Filter Topology

namespace JezernikReineke2026
/-! ## Section 2: the optimal coefficient `ε_opt` and its partner root -/

lemma sq_sqrt_disc (k : ℕ) : Real.sqrt ((k : ℝ) ^ 2 - 2 * k + 5) ^ 2 = (k : ℝ) ^ 2 - 2 * k + 5 :=
  Real.sq_sqrt (by nlinarith [sq_nonneg ((k : ℝ) - 1)])

lemma sqrt_disc_pos (k : ℕ) : 0 < Real.sqrt ((k : ℝ) ^ 2 - 2 * k + 5) :=
  Real.sqrt_pos.2 (by nlinarith [sq_nonneg ((k : ℝ) - 1)])

lemma eps_add (k : ℕ) : epsOpt k + epsHat k = k + 1 := by unfold epsHat; ring

lemma eps_mul (k : ℕ) : epsOpt k * epsHat k = (k : ℝ) - 1 := by
  unfold epsHat epsOpt; nlinarith [sq_sqrt_disc k]

lemma Ppoly_eq (k : ℕ) (x : ℝ) : Ppoly k x = (x - epsOpt k) * (x - epsHat k) := by
  unfold Ppoly; linear_combination x * eps_add k + (-1 : ℝ) * eps_mul k

/-- `ε_opt` and `ε̂_opt` are the two roots of `P(x) = x² - (k+1)x + (k-1)`, and `P(1) = -1`. -/
theorem eps_roots (k : ℕ) : Ppoly k (epsOpt k) = 0 ∧ Ppoly k (epsHat k) = 0 ∧ Ppoly k 1 = -1 := by
  refine ⟨by rw [Ppoly_eq]; ring, by rw [Ppoly_eq]; ring, by unfold Ppoly; ring⟩

lemma epsOpt_pos (k : ℕ) (hk : 2 ≤ k) : 0 < epsOpt k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h := sq_sqrt_disc k
  have hs := sqrt_disc_pos k
  unfold epsOpt
  nlinarith

lemma epsOpt_lt_one (k : ℕ) : epsOpt k < 1 := by
  have h := sq_sqrt_disc k
  have hs := sqrt_disc_pos k
  unfold epsOpt
  nlinarith [sq_nonneg (Real.sqrt ((k : ℝ) ^ 2 - 2 * k + 5) - ((k : ℝ) - 1))]

/-- `ε_opt < 1 < ε̂_opt` (for every `k ≥ 2`; `0 < ε_opt` as well). -/
theorem eps_lt_one_lt (k : ℕ) (hk : 2 ≤ k) : 0 < epsOpt k ∧ epsOpt k < 1 ∧ 1 < epsHat k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨epsOpt_pos k hk, epsOpt_lt_one k, ?_⟩
  have := epsOpt_lt_one k
  unfold epsHat; linarith

lemma epsHat_sub (k : ℕ) : epsHat k - epsOpt k = Real.sqrt ((k : ℝ) ^ 2 - 2 * k + 5) := by
  unfold epsHat epsOpt; ring

lemma not_isSquare_disc (a : ℕ) (ha : 1 ≤ a) : ¬ IsSquare (a ^ 2 + 4) := by
  rintro ⟨m, hm⟩
  have h1 : a < m := by nlinarith
  have h2 : a + 1 ≤ m := h1
  have h3 : (a + 1) ^ 2 ≤ m * m := by nlinarith
  have h4 : a ≤ 1 := by nlinarith
  have ha1 : a = 1 := by omega
  subst ha1
  have : m ≤ 3 := by nlinarith
  interval_cases m <;> omega

/-- `ε_opt` is irrational for every `k ≥ 2`. -/
theorem epsOpt_irrational (k : ℕ) (hk : 2 ≤ k) : Irrational (epsOpt k) := by
  have hcast : ((k : ℝ) ^ 2 - 2 * k + 5) = (((k - 1) ^ 2 + 4 : ℕ) : ℝ) := by
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    push_cast [this]; ring
  have hirr : Irrational (Real.sqrt ((k : ℝ) ^ 2 - 2 * k + 5)) := by
    rw [hcast]
    exact irrational_sqrt_natCast_iff.2 (not_isSquare_disc (k - 1) (by omega))
  rintro ⟨q, hq⟩
  apply hirr
  refine ⟨(k + 1 : ℚ) - 2 * q, ?_⟩
  push_cast
  rw [hq]; unfold epsOpt; ring
/-! ## Lemma 3.2 and the exponent bounds of Theorems 3.3 and 3.4 -/

lemma Eform_split (k : ℕ) (n d r : ℝ) :
    Eform k n d (d + r) =
      -(epsOpt k * d - r) * (epsHat k * d - r) - (n - 2 * d) * (((k : ℝ) - 1) * d - r) := by
  unfold Eform
  linear_combination (d ^ 2) * eps_mul k + (-(d * r)) * eps_add k

/-- **Lemma 3.2.** For `0 ≤ r ≤ d ≤ n / 2`,
`E(d, d + r) = -(ε_opt d - r)(ε̂_opt d - r) - (n - 2d)((k - 1) d - r)`,
and both terms on the right are increasing in `r` (on `[0, d]`). -/
theorem lemma_E (k : ℕ) (hk : 2 ≤ k) (n d r : ℝ) (hr : 0 ≤ r) (hrd : r ≤ d) (hdn : 2 * d ≤ n) :
    Eform k n d (d + r) =
        -(epsOpt k * d - r) * (epsHat k * d - r) - (n - 2 * d) * (((k : ℝ) - 1) * d - r) ∧
      ∀ r' : ℝ, r ≤ r' → r' ≤ d →
        -(epsOpt k * d - r) * (epsHat k * d - r) ≤ -(epsOpt k * d - r') * (epsHat k * d - r') ∧
        -(n - 2 * d) * (((k : ℝ) - 1) * d - r) ≤ -(n - 2 * d) * (((k : ℝ) - 1) * d - r') := by
  refine ⟨Eform_split k n d r, fun r' h1 h2 => ⟨?_, ?_⟩⟩
  · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have e1 : (epsOpt k * d - r) * (epsHat k * d - r) =
        ((k : ℝ) - 1) * d ^ 2 - ((k : ℝ) + 1) * d * r + r ^ 2 := by
      linear_combination (d ^ 2) * eps_mul k + (-(d * r)) * eps_add k
    have e2 : (epsOpt k * d - r') * (epsHat k * d - r') =
        ((k : ℝ) - 1) * d ^ 2 - ((k : ℝ) + 1) * d * r' + r' ^ 2 := by
      linear_combination (d ^ 2) * eps_mul k + (-(d * r')) * eps_add k
    have hd : 0 ≤ d := le_trans hr hrd
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (by nlinarith : (0 : ℝ) ≤ ((k : ℝ) + 1) * d - r - r')]
  · have : 0 ≤ n - 2 * d := by linarith
    nlinarith [mul_nonneg this (sub_nonneg.2 h1)]

lemma neg_quad_le (A B n d : ℝ) (hA : 0 < A) (hB : 0 < B) (hd : 1 ≤ d) (hdn : 2 * d ≤ n) :
    -A * d ^ 2 - B * (d * (n - 2 * d)) ≤ -(min (A / 16) (B / 2)) * n := by
  have hn : 0 ≤ n := by linarith
  have hm1 : min (A / 16) (B / 2) ≤ A / 16 := min_le_left _ _
  have hm2 : min (A / 16) (B / 2) ≤ B / 2 := min_le_right _ _
  have hm0 : 0 < min (A / 16) (B / 2) := lt_min (by linarith) (by linarith)
  rcases le_or_gt (4 * d) n with h | h
  · have h1 : n / 2 ≤ d * (n - 2 * d) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hm2 hn, sq_nonneg d]
  · have h1 : n / 16 ≤ d ^ 2 := by nlinarith
    have h2 : 0 ≤ d * (n - 2 * d) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hm1 hn]

/-- **Theorem 3.3, exponent bound.** For `ε = ε_opt - η`, every term `E(d, d + r)` of the union
bound with `1 ≤ d ≤ n/2` and `0 ≤ r < ε d` is at most `-c n` for some `c = c(k, η) > 0`. -/
theorem exponent_bound_almost (k : ℕ) (hk : 2 ≤ k) (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ n d r : ℕ, 1 ≤ d → 2 * d ≤ n → (r : ℝ) < (epsOpt k - η) * d →
      Eform k n d (d + r) ≤ -c * n := by
  obtain ⟨h0, h1, h2⟩ := eps_lt_one_lt k hk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set ε := epsOpt k - η with hε
  set A := η * (epsHat k - epsOpt k + η) with hA
  set B := (k : ℝ) - 1 - ε with hB
  have hApos : 0 < A := by rw [hA]; nlinarith
  have hBpos : 0 < B := by rw [hB, hε]; linarith
  refine ⟨min (A / 16) (B / 2), lt_min (by linarith) (by linarith), fun n d r hd hdn hr => ?_⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdn' : 2 * (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rw [Eform_split]
  have f1 : η * d ≤ epsOpt k * d - r := by nlinarith
  have f2 : (epsHat k - epsOpt k + η) * d ≤ epsHat k * d - r := by nlinarith
  have f3 : B * d ≤ ((k : ℝ) - 1) * d - r := by rw [hB]; nlinarith
  have hprod : A * (d : ℝ) ^ 2 ≤ (epsOpt k * d - r) * (epsHat k * d - r) := by
    have := mul_le_mul f1 f2 (by nlinarith) (by nlinarith)
    rw [hA]; nlinarith
  have hsec : B * (d * (n - 2 * d)) ≤ (n - 2 * d) * (((k : ℝ) - 1) * d - r) := by
    have := mul_le_mul_of_nonneg_left f3 (by linarith : (0 : ℝ) ≤ n - 2 * d); nlinarith
  have := neg_quad_le A B n d hApos hBpos hd' hdn'
  nlinarith

/-- **Theorem 3.4, odd part.** For `d < n / 2` with `d ≥ 1`: `d (n - 2d) ≥ (n - 1) / 2`. -/
theorem dim_gap (n d : ℕ) (hd : 1 ≤ d) (hdn : 2 * d < n) :
    ((n : ℝ) - 1) / 2 ≤ d * ((n : ℝ) - 2 * d) := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 2 * (d : ℝ) + 1 ≤ n := by exact_mod_cast hdn
  nlinarith

/-- **Theorem 3.4, the terms with `d < n/2`.** With `ε = ε_opt` and `0 ≤ r ≤ ε d`,
`E(d, d + r) ≤ -(k - 1 - ε) d (n - 2d)`. -/
theorem exponent_bound_opt (k : ℕ) (hk : 2 ≤ k) (n d r : ℝ) (hd : 0 ≤ d) (hdn : 2 * d ≤ n)
    (_hr : 0 ≤ r) (hre : r ≤ epsOpt k * d) :
    Eform k n d (d + r) ≤ -((k : ℝ) - 1 - epsOpt k) * d * (n - 2 * d) := by
  obtain ⟨h0, h1, h2⟩ := eps_lt_one_lt k hk
  rw [Eform_split]
  have a1 : 0 ≤ epsOpt k * d - r := by linarith
  have a2 : 0 ≤ epsHat k * d - r := by nlinarith
  have a3 : 0 ≤ n - 2 * d := by linarith
  nlinarith [mul_nonneg a1 a2, mul_nonneg a3 (by nlinarith : (0 : ℝ) ≤ ((k : ℝ) - 1) * d - r - ((k : ℝ) - 1 - epsOpt k) * d)]

/-- **Theorem 3.4, the terms with `d = n/2`.** For `n = 2d` and `0 ≤ r ≤ ⌊ε d⌋`,
`E(d, d + r) ≤ -({ε d} + (⌊ε d⌋ - r)) (ε̂ - ε) d`. -/
theorem exponent_bound_even (k : ℕ) (hk : 2 ≤ k) (d r : ℕ) (hr : (r : ℤ) ≤ ⌊epsOpt k * d⌋) :
    Eform k (2 * d) d (d + r) ≤
      -(Int.fract (epsOpt k * d) + ((⌊epsOpt k * d⌋ : ℝ) - r)) * (epsHat k - epsOpt k) * d := by
  obtain ⟨h0, h1, h2⟩ := eps_lt_one_lt k hk
  rw [Eform_split]
  have hfr : epsOpt k * d - r = Int.fract (epsOpt k * d) + ((⌊epsOpt k * d⌋ : ℝ) - r) := by
    rw [Int.fract]; ring
  have hr' : (r : ℝ) ≤ (⌊epsOpt k * d⌋ : ℝ) := by exact_mod_cast hr
  have hfl : (⌊epsOpt k * d⌋ : ℝ) ≤ epsOpt k * d := Int.floor_le _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have a1 : 0 ≤ epsOpt k * d - r := by linarith
  have a2 : (epsHat k - epsOpt k) * d ≤ epsHat k * d - r := by nlinarith
  rw [← hfr]
  nlinarith [mul_le_mul_of_nonneg_left a2 a1]
/-! ## Section 3.3: the Fibonacci dimensions (`k = 2`) -/

lemma cassini (n : ℕ) :
    (Nat.fib (n + 2) : ℤ) * Nat.fib n - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (Nat.fib (n + 3) : ℤ) = Nat.fib (n + 2) + Nat.fib (n + 1) := by
      rw [show n + 3 = (n + 1) + 2 by ring, Nat.fib_add_two]; push_cast; ring
    have h2 : (Nat.fib (n + 2) : ℤ) = Nat.fib (n + 1) + Nat.fib n := by
      rw [Nat.fib_add_two]; push_cast; ring
    rw [show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring, h1, pow_succ]
    linear_combination (-1 : ℤ) * ih + (-(Nat.fib (n + 2) : ℤ)) * h2

/-- Cassini's identity in the form used in Section 3.3: with `d = F_{2j}`, `r = F_{2j-2}`,
`d r - F_{2j-1}² = -1`, `F_{2j-1} + r = d`, and `d² + r² - 3 d r = 1`. -/
theorem fib_cassini (j : ℕ) (hj : 1 ≤ j) :
    (Nat.fib (2 * j) : ℤ) * Nat.fib (2 * j - 2) - (Nat.fib (2 * j - 1) : ℤ) ^ 2 = -1 ∧
      Nat.fib (2 * j - 1) + Nat.fib (2 * j - 2) = Nat.fib (2 * j) ∧
      ((Nat.fib (2 * j) : ℤ) ^ 2 + (Nat.fib (2 * j - 2) : ℤ) ^ 2 -
        3 * Nat.fib (2 * j) * Nat.fib (2 * j - 2) = 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [show 2 * (m + 1) = 2 * m + 2 by ring, show 2 * m + 2 - 2 = 2 * m by omega,
    show 2 * m + 2 - 1 = 2 * m + 1 by omega]
  have hc := cassini (2 * m)
  have hneg : ((-1 : ℤ)) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hneg] at hc
  have hadd : Nat.fib (2 * m + 2) = Nat.fib (2 * m + 1) + Nat.fib (2 * m) := by
    rw [Nat.fib_add_two]; ring
  refine ⟨hc, by omega, ?_⟩
  have h' : (Nat.fib (2 * m + 2) : ℤ) = Nat.fib (2 * m + 1) + Nat.fib (2 * m) := by
    exact_mod_cast hadd
  rw [h'] at hc ⊢
  linear_combination (-1 : ℤ) * hc

lemma fib_rel (j : ℕ) (hj : 1 ≤ j) :
    (Nat.fib (2 * j) : ℝ) ^ 2 + (Nat.fib (2 * j - 2) : ℝ) ^ 2 -
      3 * Nat.fib (2 * j) * Nat.fib (2 * j - 2) = 1 := by
  exact_mod_cast (fib_cassini j hj).2.2

lemma fib_r_le (j : ℕ) (hj : 1 ≤ j) : 2 * Nat.fib (2 * j - 2) ≤ Nat.fib (2 * j) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [show 2 * (m + 1) = 2 * m + 2 by ring, show 2 * m + 2 - 2 = 2 * m by omega, Nat.fib_add_two]
  have := Nat.fib_mono (show 2 * m ≤ 2 * m + 1 by omega)
  omega

lemma fib_d_pos (j : ℕ) (hj : 1 ≤ j) : 1 ≤ Nat.fib (2 * j) :=
  Nat.fib_pos.2 (by omega)

/-- For `k = 2`: `ε_opt = (3 - √5)/2` and `ε̂_opt = ε_opt⁻¹`. -/
theorem eps_two : epsOpt 2 = (3 - Real.sqrt 5) / 2 ∧ epsHat 2 = (epsOpt 2)⁻¹ := by
  have h1 : epsOpt 2 = (3 - Real.sqrt 5) / 2 := by unfold epsOpt; norm_num
  refine ⟨h1, ?_⟩
  have hm := eps_mul 2
  have hp := (eps_lt_one_lt 2 le_rfl).1
  norm_num at hm
  field_simp
  linarith

/-- Footnote to Theorem 3.7: with `k = 2`, `n = 2d`, `d = F_{2j}`, `r = F_{2j-2}` (`j ≥ 1`),
`E(d, d + r) = -(d² + r² - 3 d r) = -1`. -/
theorem fib_E (j : ℕ) (hj : 1 ≤ j) :
    Eform 2 (2 * (Nat.fib (2 * j) : ℝ)) (Nat.fib (2 * j)) (Nat.fib (2 * j) + Nat.fib (2 * j - 2))
      = -1 := by
  have h := fib_rel j hj
  unfold Eform; push_cast
  linear_combination (-1 : ℝ) * h

/-- Footnote to Theorem 3.7: `(ε d - r)(ε⁻¹ d - r) = 1` with the second factor larger than `1`,
so `0 < ε d - r < 1` and `r = ⌊ε d⌋` (`ε = ε_opt` for `k = 2`, `d = F_{2j}`, `r = F_{2j-2}`). -/
theorem fib_factor (j : ℕ) (hj : 1 ≤ j) :
    (epsOpt 2 * Nat.fib (2 * j) - Nat.fib (2 * j - 2)) *
        ((epsOpt 2)⁻¹ * Nat.fib (2 * j) - Nat.fib (2 * j - 2)) = 1 ∧
      1 < (epsOpt 2)⁻¹ * Nat.fib (2 * j) - Nat.fib (2 * j - 2) ∧
      0 < epsOpt 2 * Nat.fib (2 * j) - Nat.fib (2 * j - 2) ∧
      epsOpt 2 * Nat.fib (2 * j) - Nat.fib (2 * j - 2) < 1 ∧
      ⌊epsOpt 2 * Nat.fib (2 * j)⌋₊ = Nat.fib (2 * j - 2) := by
  have hE := fib_E j hj
  rw [show (Nat.fib (2 * j) : ℝ) + Nat.fib (2 * j - 2) = Nat.fib (2 * j) + Nat.fib (2 * j - 2)
    from rfl, Eform_split] at hE
  rw [← (eps_two).2]
  have hd : (1 : ℝ) ≤ (Nat.fib (2 * j) : ℝ) := by exact_mod_cast fib_d_pos j hj
  have hrd : 2 * (Nat.fib (2 * j - 2) : ℝ) ≤ (Nat.fib (2 * j) : ℝ) := by
    exact_mod_cast fib_r_le j hj
  have hr0 : (0 : ℝ) ≤ (Nat.fib (2 * j - 2) : ℝ) := Nat.cast_nonneg _
  set d : ℝ := (Nat.fib (2 * j) : ℝ)
  set r : ℝ := (Nat.fib (2 * j - 2) : ℝ)
  have hprod : (epsOpt 2 * d - r) * (epsHat 2 * d - r) = 1 := by
    have : (2 * d - 2 * d) = 0 := by ring
    rw [this] at hE; linarith
  have hhat : 2 < epsHat 2 := by
    rw [eps_two.2, eps_two.1]
    have h5 : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h5' : 2 < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [lt_inv_comm₀ (by norm_num) (by linarith)]
    linarith
  have h2 : 1 < epsHat 2 * d - r := by nlinarith
  have h1pos : 0 < epsOpt 2 * d - r := by
    by_contra hc; have hc' := not_lt.mp hc; nlinarith
  have h1lt : epsOpt 2 * d - r < 1 := by
    by_contra hc; have hc' := not_lt.mp hc; nlinarith
  refine ⟨hprod, h2, h1pos, h1lt, ?_⟩
  rw [Nat.floor_eq_iff (by nlinarith [(eps_lt_one_lt 2 le_rfl).1])]
  constructor <;> linarith

/-- Proof of Proposition 3.9, footnote: `E(d + 1, d + r) - E(d, d + r) = -1 - 3(d - r) ≤ -1 - 1.5 d`
(`k = 2`, `n = 2d`, `d = F_{2j}`, `r = F_{2j-2}`). -/
theorem fib_E_step (j : ℕ) (hj : 1 ≤ j) :
    Eform 2 (2 * (Nat.fib (2 * j) : ℝ)) (Nat.fib (2 * j) + 1) (Nat.fib (2 * j) + Nat.fib (2 * j - 2)) -
        Eform 2 (2 * (Nat.fib (2 * j) : ℝ)) (Nat.fib (2 * j)) (Nat.fib (2 * j) + Nat.fib (2 * j - 2))
      = -1 - 3 * ((Nat.fib (2 * j) : ℝ) - Nat.fib (2 * j - 2)) ∧
    -1 - 3 * ((Nat.fib (2 * j) : ℝ) - Nat.fib (2 * j - 2)) ≤ -1 - 1.5 * (Nat.fib (2 * j) : ℝ) := by
  have hrd : 2 * (Nat.fib (2 * j - 2) : ℝ) ≤ Nat.fib (2 * j) := by exact_mod_cast fib_r_le j hj
  refine ⟨by unfold Eform; push_cast; ring, by linarith⟩

/-- Proof of Proposition 3.12, footnote: `10/27 < ε_opt < 4/9` for `k = 2`. -/
theorem eps_two_bounds : (10 : ℝ) / 27 < epsOpt 2 ∧ epsOpt 2 < 4 / 9 := by
  rw [eps_two.1]
  have h1 : Real.sqrt 5 < 61 / 27 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : 19 / 9 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  constructor <;> linarith

/-- Along the Fibonacci dimensions the hypothesis of Theorem 3.4 fails (Remark 3.6 and the start of
Section 3.3): `d {ε_opt d} ≤ 1/√5` for every `d = F_{2j}`, `j ≥ 1`. -/
theorem fib_condition_fails (j : ℕ) (hj : 1 ≤ j) :
    (Nat.fib (2 * j) : ℝ) * Int.fract (epsOpt 2 * Nat.fib (2 * j)) ≤ 1 / Real.sqrt 5 := by
  obtain ⟨hprod, h2, h1pos, h1lt, hfl⟩ := fib_factor j hj
  rw [← (eps_two).2] at hprod h2
  have hd : (1 : ℝ) ≤ (Nat.fib (2 * j) : ℝ) := by exact_mod_cast fib_d_pos j hj
  set d : ℝ := (Nat.fib (2 * j) : ℝ)
  set r : ℝ := (Nat.fib (2 * j - 2) : ℝ)
  have hfr : Int.fract (epsOpt 2 * d) = epsOpt 2 * d - r := by
    rw [Int.fract_eq_iff]
    refine ⟨h1pos.le, h1lt, (Nat.fib (2 * j - 2) : ℤ), ?_⟩
    push_cast; ring
  have hs : epsHat 2 - epsOpt 2 = Real.sqrt 5 := by rw [epsHat_sub]; norm_num
  have hs0 : 0 < Real.sqrt 5 := by positivity
  have hge : Real.sqrt 5 * d ≤ epsHat 2 * d - r := by nlinarith
  rw [hfr, le_div_iff₀ hs0]
  nlinarith [mul_le_mul_of_nonneg_left hge (by nlinarith : (0 : ℝ) ≤ d * (epsOpt 2 * d - r))]
/-! ## Lemma 3.10, Proposition 3.12: exponent bookkeeping; the second moment method -/

/-- **Lemma 3.10, footnote.** With `a = u(2d - 2r - w)`, `b = (d - u)(d - r)` and the count exponent
`c = (2r+w)(2d-2r-w) + u(2r+w-u) + 2((d-r-w)(d-r) + (d-u) r)`, the relation `d² + r² - 3dr = 1`
gives `c - 2a - 4b = -u² + w(3u - w - 2r) - 2`; and for `w = 0`, `2a + 4b = 4 d (d - r)`. -/
theorem pairs_exponent (d r u w : ℤ) (hrel : d ^ 2 + r ^ 2 - 3 * d * r = 1) :
    ((2 * r + w) * (2 * d - 2 * r - w) + u * (2 * r + w - u) +
        2 * ((d - r - w) * (d - r) + (d - u) * r)) -
        2 * (u * (2 * d - 2 * r - w)) - 4 * ((d - u) * (d - r)) =
      -u ^ 2 + w * (3 * u - w - 2 * r) - 2 ∧
    2 * (u * (2 * d - 2 * r - 0)) + 4 * ((d - u) * (d - r)) = 4 * d * (d - r) := by
  constructor
  · linear_combination (-2 : ℤ) * hrel
  · ring

/-- **Proposition 3.12, footnote (concavity).** `G(u) = -u² + w(3u - w - 2r)` is maximal at
`u = 3w/2`; if `3w/2 ≥ d - 3c` with `c = d - r - w` and `w ≥ 0`, then `G ≤ -w(27r - 10d)/6`. -/
theorem G_bound_vertex (d r u w : ℝ) (hw : 0 ≤ w) (hvert : d - 3 * (d - r - w) ≤ 3 * w / 2) :
    -u ^ 2 + w * (3 * u - w - 2 * r) ≤ 5 * w ^ 2 / 4 - 2 * r * w ∧
      -u ^ 2 + w * (3 * u - w - 2 * r) ≤ -w * (27 * r - 10 * d) / 6 := by
  have h1 : -u ^ 2 + w * (3 * u - w - 2 * r) ≤ 5 * w ^ 2 / 4 - 2 * r * w := by
    nlinarith [sq_nonneg (u - 3 * w / 2)]
  refine ⟨h1, ?_⟩
  have h2 : w ≤ (4 * d - 6 * r) / 3 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hw]

/-- **Proposition 3.12, footnote (other case).** If `u ≥ d - 3c > 3w/2` with `c = d - r - w` and
`d² + r² - 3dr = 1`, then `G = -u² + w(3u - w - 2r) ≤ 1 - c(4d - 9r + c)`. -/
theorem G_bound_edge (d r u w : ℝ) (hrel : d ^ 2 + r ^ 2 - 3 * d * r = 1)
    (hu : d - 3 * (d - r - w) ≤ u) (hvert : 3 * w / 2 < d - 3 * (d - r - w)) :
    -u ^ 2 + w * (3 * u - w - 2 * r) ≤ 1 - (d - r - w) * (4 * d - 9 * r + (d - r - w)) := by
  set u0 := d - 3 * (d - r - w) with hu0
  have hG0 : -u0 ^ 2 + w * (3 * u0 - w - 2 * r) = 1 - (d - r - w) * (4 * d - 9 * r + (d - r - w)) := by
    rw [hu0]; linear_combination (1 : ℝ) * hrel
  have : -u ^ 2 + w * (3 * u - w - 2 * r) ≤ -u0 ^ 2 + w * (3 * u0 - w - 2 * r) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hu) (by linarith : (0 : ℝ) ≤ u + u0 - 3 * w)]
  linarith

lemma eps_two_fine : (10.3 : ℝ) / 27 < epsOpt 2 ∧ epsOpt 2 < 0.39 := by
  rw [eps_two.1]
  have h1 : Real.sqrt 5 < 3 - 2 * 10.3 / 27 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : 2.22 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  constructor <;> linarith

/-- **Proposition 3.12, footnote (conclusion).** Along `d = F_{2j}`, `r = F_{2j-2}`: there is
`δ > 0` with `G ≤ 1 - δ d` for all large `j` and all `u, w` with `w ≥ 1`, `c = d - r - w ≥ 1` and
`u ≥ d - 3c`. -/
theorem G_bound_fib : ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ, ∀ j ≥ J, ∀ u w : ℝ, 1 ≤ w →
    1 ≤ (Nat.fib (2 * j) : ℝ) - Nat.fib (2 * j - 2) - w →
    (Nat.fib (2 * j) : ℝ) - 3 * ((Nat.fib (2 * j) : ℝ) - Nat.fib (2 * j - 2) - w) ≤ u →
    -u ^ 2 + w * (3 * u - w - 2 * Nat.fib (2 * j - 2)) ≤ 1 - δ * Nat.fib (2 * j) := by
  refine ⟨1 / 40, by norm_num, 7, fun j hj u w hw hc hu => ?_⟩
  have hj1 : 1 ≤ j := by omega
  obtain ⟨_, _, h1pos, h1lt, _⟩ := fib_factor j hj1
  have hrel := fib_rel j hj1
  have hbig : (377 : ℝ) ≤ Nat.fib (2 * j) := by
    have : Nat.fib 14 ≤ Nat.fib (2 * j) := Nat.fib_mono (by omega)
    have h14 : Nat.fib 14 = 377 := by decide
    exact_mod_cast h14 ▸ this
  obtain ⟨e1, e2⟩ := eps_two_fine
  set d : ℝ := (Nat.fib (2 * j) : ℝ)
  set r : ℝ := (Nat.fib (2 * j - 2) : ℝ)
  rcases le_or_gt (d - 3 * (d - r - w)) (3 * w / 2) with hv | hv
  · have hG := (G_bound_vertex d r u w (by linarith) hv).2
    have hpos : d / 40 * 6 ≤ 27 * r - 10 * d := by nlinarith
    nlinarith
  · have hG := G_bound_edge d r u w hrel hu hv
    have h49 : 0 ≤ 4 * d - 9 * r - d / 40 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ 4 * d - 9 * r + (d - r - w))]

/-- **Second moment method** (used in the proof of Theorem 3.7): for a nonnegative integer random
variable `X` on a finite uniform space, `(E X)² ≤ P(X ≥ 1) · E(X²)`, i.e.
`P(X ≥ 1) ≥ (E X)² / E(X²)`. -/
theorem second_moment_method {Ω : Type*} [Fintype Ω] (X : Ω → ℕ) :
    ((∑ ω, (X ω : ℝ)) / Fintype.card Ω) ^ 2 ≤
      ((Finset.univ.filter (fun ω => 1 ≤ X ω)).card / (Fintype.card Ω : ℝ)) *
        ((∑ ω, (X ω : ℝ) ^ 2) / Fintype.card Ω) := by
  have hsum : ∑ ω, (X ω : ℝ) = ∑ ω, (X ω : ℝ) * (if 1 ≤ X ω then 1 else 0) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs with h
    · ring
    · have : X ω = 0 := by omega
      simp [this]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ω => (X ω : ℝ))
    (fun ω => if 1 ≤ X ω then (1 : ℝ) else 0)
  have hind : ∑ ω, (if 1 ≤ X ω then (1 : ℝ) else 0) ^ 2 =
      ((Finset.univ.filter (fun ω => 1 ≤ X ω)).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> norm_num
  rw [← hsum, hind] at hcs
  rw [div_pow, mul_comm, div_mul_div_comm, mul_comm (∑ ω, (X ω : ℝ) ^ 2), ← sq]
  exact div_le_div_of_nonneg_right (le_of_le_of_eq hcs (mul_comm _ _)) (by positivity)
/-! ## Section 3.1: Gaussian binomials and the constant `C_q`; the numbers for `q = 2` -/

/-- Partial products `Π_{i < N} (1 - q^(-(i+1)))`. -/
noncomputable def Qp (q : ℝ) (N : ℕ) : ℝ := ∏ i ∈ Finset.range N, (1 - q ^ (-((i : ℤ) + 1)))

lemma zpow_neg_succ (q : ℝ) (i : ℕ) : q ^ (-((i : ℤ) + 1)) = (q ^ (i + 1))⁻¹ := by
  rw [zpow_neg]; norm_cast

lemma x_bounds (q : ℝ) (hq : 2 ≤ q) (i : ℕ) :
    0 ≤ q ^ (-((i : ℤ) + 1)) ∧ q ^ (-((i : ℤ) + 1)) ≤ 1 / 2 := by
  rw [zpow_neg_succ]
  have h1 : (2 : ℝ) ≤ q ^ (i + 1) := le_trans hq (le_self_pow₀ (by linarith) (by omega))
  refine ⟨by positivity, ?_⟩
  rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith

lemma Qp_pos (q : ℝ) (hq : 2 ≤ q) (N : ℕ) : 0 < Qp q N :=
  Finset.prod_pos fun i _ => by linarith [(x_bounds q hq i).2]

lemma Qp_anti (q : ℝ) (hq : 2 ≤ q) {M N : ℕ} (h : M ≤ N) : Qp q N ≤ Qp q M := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold Qp; rw [Finset.prod_range_add]
  have hpos : 0 ≤ ∏ i ∈ Finset.range M, (1 - q ^ (-((i : ℤ) + 1))) :=
    Finset.prod_nonneg fun i _ => by linarith [(x_bounds q hq i).2]
  have hle : ∏ i ∈ Finset.range t, (1 - q ^ (-(((M + i : ℕ) : ℤ) + 1))) ≤ 1 :=
    Finset.prod_le_one (fun i _ => by linarith [(x_bounds q hq (M + i)).2])
      (fun i _ => by linarith [(x_bounds q hq (M + i)).1])
  calc _ ≤ (∏ i ∈ Finset.range M, (1 - q ^ (-((i : ℤ) + 1)))) * 1 :=
        mul_le_mul_of_nonneg_left hle hpos
    _ = _ := mul_one _

/-- Weierstrass product inequality `Π (1 - x_i) ≥ 1 - Σ x_i` for `0 ≤ x_i ≤ 1`. -/
lemma prod_one_sub_ge (x : ℕ → ℝ) (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) (N : ℕ) :
    1 - ∑ i ∈ Finset.range N, x i ≤ ∏ i ∈ Finset.range N, (1 - x i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range N, x i := Finset.sum_nonneg fun i _ => h0 i
    have := mul_le_mul_of_nonneg_right ih (by linarith [h1 N] : 0 ≤ 1 - x N)
    nlinarith [h0 N]

lemma geom_tail (q : ℝ) (hq : 2 ≤ q) (m N : ℕ) :
    ∑ i ∈ Finset.range N, q ^ (-(((m + i : ℕ) : ℤ) + 1)) ≤ (q ^ m)⁻¹ / (q - 1) := by
  have hq1 : 0 < q - 1 := by linarith
  have hterm : ∀ i : ℕ, q ^ (-(((m + i : ℕ) : ℤ) + 1)) = (q ^ m)⁻¹ * (q⁻¹ * (q⁻¹) ^ i) := by
    intro i
    rw [zpow_neg_succ, show m + i + 1 = m + 1 + i by ring, pow_add, pow_add, pow_one, mul_inv,
      mul_inv, inv_pow]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Finset.mul_sum, geom_sum_eq (by
      have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith); exact this.ne) N]
  have hqi : 0 < q⁻¹ := by positivity
  have hqi1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hpow : 0 ≤ q⁻¹ ^ N := by positivity
  have hm : 0 < (q ^ m)⁻¹ := by positivity
  rw [div_eq_mul_inv (q ^ m)⁻¹]
  apply mul_le_mul_of_nonneg_left _ hm.le
  have hne : q⁻¹ - 1 ≠ 0 := by linarith
  rw [show q⁻¹ * ((q⁻¹ ^ N - 1) / (q⁻¹ - 1)) = (1 - q⁻¹ ^ N) / (q - 1) by
    have h1q : (1 : ℝ) - q ≠ 0 := by linarith
    have hq0 : q ≠ 0 := by linarith
    field_simp
    ring]
  rw [div_le_iff₀ hq1, inv_mul_cancel₀ hq1.ne']
  linarith

/-- Lower bound for every partial product from a fixed prefix of length `m`. -/
lemma Qp_lower (q : ℝ) (hq : 2 ≤ q) (m N : ℕ) :
    Qp q m * (1 - (q ^ m)⁻¹ / (q - 1)) ≤ Qp q N := by
  have hQm := Qp_pos q hq m
  have hq1 : 0 < q - 1 := by linarith
  rcases le_or_gt m N with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    unfold Qp; rw [Finset.prod_range_add]
    apply mul_le_mul_of_nonneg_left _ hQm.le
    have hw := prod_one_sub_ge (fun i => q ^ (-(((m + i : ℕ) : ℤ) + 1)))
      (fun i => (x_bounds q hq (m + i)).1) (fun i => by linarith [(x_bounds q hq (m + i)).2]) t
    have hg := geom_tail q hq m t
    linarith
  · have h1 := Qp_anti q hq h.le
    have : 0 ≤ (q ^ m)⁻¹ / (q - 1) := by positivity
    nlinarith

lemma Pp_eq (q : ℝ) (N : ℕ) :
    ∏ i ∈ Finset.range N, (1 - q ^ (-((i : ℤ) + 1)))⁻¹ = (Qp q N)⁻¹ := by
  unfold Qp; rw [Finset.prod_inv_distrib]

lemma Cq_bdd (q : ℝ) (hq : 2 ≤ q) (m : ℕ) (hm : 0 < 1 - (q ^ m)⁻¹ / (q - 1)) :
    BddAbove (Set.range fun N : ℕ => ∏ i ∈ Finset.range N, (1 - q ^ (-((i : ℤ) + 1)))⁻¹) := by
  refine ⟨(Qp q m * (1 - (q ^ m)⁻¹ / (q - 1)))⁻¹, ?_⟩
  rintro _ ⟨N, rfl⟩
  show (∏ i ∈ Finset.range N, (1 - q ^ (-((i : ℤ) + 1)))⁻¹) ≤ _
  rw [Pp_eq]
  exact inv_anti₀ (mul_pos (Qp_pos q hq m) hm) (Qp_lower q hq m N)

lemma one_tail_pos (q : ℝ) (hq : 2 ≤ q) : 0 < 1 - (q ^ 1)⁻¹ / (q - 1) := by
  rw [pow_one, sub_pos, div_lt_one (by linarith)]
  have : q⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  linarith

/-- Two-sided bounds on `C_q` from the partial product of length `m`:
`(Q_m)⁻¹ ≤ C_q ≤ (Q_m (1 - q^(-m)/(q-1)))⁻¹`. -/
lemma Cq_bounds_aux (q : ℝ) (hq : 2 ≤ q) (m : ℕ) (hm : 0 < 1 - (q ^ m)⁻¹ / (q - 1)) :
    (Qp q m)⁻¹ ≤ Cq q ∧ Cq q ≤ (Qp q m * (1 - (q ^ m)⁻¹ / (q - 1)))⁻¹ := by
  have hb := Cq_bdd q hq 1 (one_tail_pos q hq)
  constructor
  · unfold Cq; rw [← Pp_eq]; exact le_ciSup hb m
  · unfold Cq
    exact ciSup_le fun N => by
      rw [Pp_eq]; exact inv_anti₀ (mul_pos (Qp_pos q hq m) hm) (Qp_lower q hq m N)

lemma one_le_Cq (q : ℝ) (hq : 2 ≤ q) : 1 ≤ Cq q := by
  have h1 := (Cq_bounds_aux q hq 1 (one_tail_pos q hq)).1
  have h0 : Qp q 0 = 1 := by simp [Qp]
  have h2 : Qp q 1 ≤ 1 := h0 ▸ Qp_anti q hq (Nat.zero_le 1)
  exact le_trans (one_le_inv₀ (Qp_pos q hq 1) |>.2 h2) h1

/-- **Section 3.1.** Two-sided bounds for `C_q` from the partial product `Π_{i ≤ m} (1 - q^(-i))`:
`(Π_{i ≤ m})⁻¹ ≤ C_q ≤ (Π_{i ≤ m} · (1 - q^(-m)/(q - 1)))⁻¹`. -/
theorem Cq_bounds (q : ℝ) (hq : 2 ≤ q) (m : ℕ) (hm : 0 < 1 - (q ^ m)⁻¹ / (q - 1)) :
    (∏ i ∈ Finset.range m, (1 - q ^ (-((i : ℤ) + 1))))⁻¹ ≤ Cq q ∧
      Cq q ≤ ((∏ i ∈ Finset.range m, (1 - q ^ (-((i : ℤ) + 1)))) * (1 - (q ^ m)⁻¹ / (q - 1)))⁻¹ :=
  Cq_bounds_aux q hq m hm
/-! ## Section 3.1 bound on Gaussian binomials; Lemma 3.8 ratio; the numbers of Theorem 3.7 -/

lemma qBinom_succ (q : ℝ) (n d : ℕ) :
    qBinom q n (d + 1) = qBinom q n d * ((q ^ (n - d) - 1) / (q ^ (d + 1) - 1)) := by
  unfold qBinom; rw [Finset.prod_range_succ]

lemma qBinom_mul_Qp_le (q : ℝ) (hq : 2 ≤ q) (n : ℕ) :
    ∀ d, d ≤ n → qBinom q n d * Qp q d ≤ q ^ (d * (n - d)) := by
  intro d
  induction d with
  | zero => intro _; simp [qBinom, Qp]
  | succ d ih =>
    intro hd
    have ih' := ih (by omega)
    obtain ⟨t, rfl⟩ : ∃ t, n = d + 1 + t := ⟨n - (d + 1), by omega⟩
    have hq0 : 0 < q := by linarith
    have hA : (1 : ℝ) < q ^ (d + 1) := one_lt_pow₀ (by linarith) (by omega)
    have hB : (1 : ℝ) ≤ q ^ (t + 1) := one_le_pow₀ (by linarith)
    have hnd : d + 1 + t - d = t + 1 := by omega
    have hnd' : d + 1 + t - (d + 1) = t := by omega
    rw [hnd] at ih'
    rw [qBinom_succ, hnd, hnd']
    unfold Qp at ih' ⊢
    rw [Finset.prod_range_succ]
    rw [zpow_neg_succ]
    have hfac : ((q ^ (t + 1) - 1) / (q ^ (d + 1) - 1)) * (1 - (q ^ (d + 1))⁻¹) =
        (q ^ (t + 1) - 1) / q ^ (d + 1) := by
      have hA1 : q ^ (d + 1) - 1 ≠ 0 := by linarith
      field_simp
    have hle : (q ^ (t + 1) - 1) / q ^ (d + 1) ≤ q ^ (t + 1) / q ^ (d + 1) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hexp : q ^ (d * (t + 1)) * (q ^ (t + 1) / q ^ (d + 1)) = q ^ ((d + 1) * t) := by
      rw [mul_div_assoc', div_eq_iff (by positivity), ← pow_add, ← pow_add]
      congr 1; ring
    have hpos : 0 ≤ (q ^ (t + 1) - 1) / q ^ (d + 1) := div_nonneg (by linarith) (by positivity)
    calc qBinom q (d + 1 + t) d * ((q ^ (t + 1) - 1) / (q ^ (d + 1) - 1)) *
          ((∏ i ∈ Finset.range d, (1 - q ^ (-((i : ℤ) + 1)))) * (1 - (q ^ (d + 1))⁻¹))
        = (qBinom q (d + 1 + t) d * ∏ i ∈ Finset.range d, (1 - q ^ (-((i : ℤ) + 1)))) *
          (((q ^ (t + 1) - 1) / (q ^ (d + 1) - 1)) * (1 - (q ^ (d + 1))⁻¹)) := by ring
      _ = (qBinom q (d + 1 + t) d * ∏ i ∈ Finset.range d, (1 - q ^ (-((i : ℤ) + 1)))) *
          ((q ^ (t + 1) - 1) / q ^ (d + 1)) := by rw [hfac]
      _ ≤ q ^ (d * (t + 1)) * ((q ^ (t + 1) - 1) / q ^ (d + 1)) :=
          mul_le_mul_of_nonneg_right ih' hpos
      _ ≤ q ^ (d * (t + 1)) * (q ^ (t + 1) / q ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = q ^ ((d + 1) * t) := hexp

/-- **Section 3.1.** `[n choose d]_q ≤ C_q q^(d(n-d))` for `d ≤ n` (and every real `q ≥ 2`). -/
theorem qBinom_le_Cq (q : ℝ) (hq : 2 ≤ q) (n d : ℕ) (hd : d ≤ n) :
    qBinom q n d ≤ Cq q * q ^ (d * (n - d)) := by
  have h1 := qBinom_mul_Qp_le q hq n d hd
  have hQ := Qp_pos q hq d
  have hC := (Cq_bounds_aux q hq 1 (one_tail_pos q hq))
  have hCd : (Qp q d)⁻¹ ≤ Cq q := by
    unfold Cq; rw [← Pp_eq]; exact le_ciSup (Cq_bdd q hq 1 (one_tail_pos q hq)) d
  calc qBinom q n d = (qBinom q n d * Qp q d) * (Qp q d)⁻¹ := by field_simp
    _ ≤ q ^ (d * (n - d)) * (Qp q d)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ q ^ (d * (n - d)) * Cq q := mul_le_mul_of_nonneg_left hCd (by positivity)
    _ = Cq q * q ^ (d * (n - d)) := mul_comm _ _

lemma qBinom_succ_self (q : ℝ) (hq : 2 ≤ q) (d : ℕ) :
    qBinom q (d + 1) d = (q ^ (d + 1) - 1) / (q - 1) := by
  have hq1 : 0 < q - 1 := by linarith
  unfold qBinom
  rw [Finset.prod_div_distrib]
  have hnum : ∏ i ∈ Finset.range d, (q ^ (d + 1 - i) - 1) =
      ∏ i ∈ Finset.range d, (q ^ (i + 2) - 1) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi => ?_
    have : i < d := Finset.mem_range.1 hi
    congr 2; omega
  have hden : (∏ i ∈ Finset.range d, (q ^ (i + 1) - 1)) * (q ^ (d + 1) - 1) =
      (q - 1) * ∏ i ∈ Finset.range d, (q ^ (i + 2) - 1) := by
    rw [← Finset.prod_range_succ, Finset.prod_range_succ']
    simp only [zero_add, pow_one]; ring
  have hpos : 0 < ∏ i ∈ Finset.range d, (q ^ (i + 1) - 1) :=
    Finset.prod_pos fun i _ => by
      have : (2 : ℝ) ≤ q ^ (i + 1) := le_trans hq (le_self_pow₀ (by linarith) (by omega)); linarith
  rw [hnum, div_eq_div_iff hpos.ne' hq1.ne']
  linarith [hden]

/-- **Lemma 3.8, the Gaussian binomial step.** For `κ > d`:
`[κ choose d]_q = (q^(d+1) - 1)/(q^(κ-d) - 1) · [κ choose d+1]_q`, and
`(q^(d+1) - 1)/(q^(κ-d) - 1) ≤ [d+1 choose d]_q ≤ C_q q^d`. -/
theorem qBinom_ratio (q : ℝ) (hq : 2 ≤ q) (κ d : ℕ) (hκ : d < κ) :
    qBinom q κ d = (q ^ (d + 1) - 1) / (q ^ (κ - d) - 1) * qBinom q κ (d + 1) ∧
      (q ^ (d + 1) - 1) / (q ^ (κ - d) - 1) ≤ qBinom q (d + 1) d ∧
      qBinom q (d + 1) d ≤ Cq q * q ^ d := by
  have hq1 : 0 < q - 1 := by linarith
  have hk : q ≤ q ^ (κ - d) := le_self_pow₀ (by linarith) (by omega)
  have hk1 : 0 < q ^ (κ - d) - 1 := by linarith
  have hA : 0 ≤ q ^ (d + 1) - 1 := by
    have : (1 : ℝ) ≤ q ^ (d + 1) := one_le_pow₀ (by linarith); linarith
  have hA' : 0 < q ^ (d + 1) - 1 := by
    have : q ≤ q ^ (d + 1) := le_self_pow₀ (by linarith) (by omega); linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [qBinom_succ]; field_simp
  · rw [qBinom_succ_self q hq d]
    exact div_le_div_of_nonneg_left hA hq1 (by linarith)
  · have := qBinom_le_Cq q hq (d + 1) d (by omega)
    rwa [show d * (d + 1 - d) = d by rw [show d + 1 - d = 1 by omega, mul_one]] at this

lemma Qp_two_16 : Qp 2 16 = ∏ i ∈ Finset.range 16, (1 - ((2 : ℝ) ^ (i + 1))⁻¹) := by
  unfold Qp; exact Finset.prod_congr rfl fun i _ => by rw [zpow_neg_succ]

/-- The numbers after Theorem 3.7 for `q = 2`: `C_2 ≈ 3.463` (`3.4626 < C_2 < 3.4628`),
`λ_2 ≈ 5.995` (`5.995 < λ_2 < 5.996`), and `λ_2/(1 + λ_2) > 0.857`. -/
theorem numbers_q_two :
    3.4626 < Cq 2 ∧ Cq 2 < 3.4628 ∧ 5.995 < lam 2 ∧ lam 2 < 5.996 ∧
      0.857 < lam 2 / (1 + lam 2) := by
  have hm : (0 : ℝ) < 1 - ((2 : ℝ) ^ 16)⁻¹ / (2 - 1) := by norm_num
  obtain ⟨hL, hU⟩ := Cq_bounds_aux 2 le_rfl 16 hm
  rw [Qp_two_16] at hL hU
  simp only [Finset.prod_range_succ, Finset.prod_range_zero] at hL hU
  norm_num at hL hU
  have hl : (3.46269 : ℝ) ≤ Cq 2 := le_trans (by norm_num) hL
  have hu : Cq 2 ≤ 3.46275 := le_trans hU (by norm_num)
  have hlam : lam 2 = Cq 2 ^ 2 / 2 := rfl
  have hl2 : 5.995 < lam 2 := by rw [hlam]; nlinarith
  have hu2 : lam 2 < 5.996 := by rw [hlam]; nlinarith
  refine ⟨by linarith, by linarith, hl2, hu2, ?_⟩
  rw [lt_div_iff₀ (by linarith)]; linarith

/-- After Theorem 3.7: "for large `q`, both bounds are of order `1/q`":
`1/(q+1) ≤ λ_q/(1+λ_q)` and `λ_q ≤ 16/q` for every `q ≥ 2`. -/
theorem bounds_order_inv_q (q : ℝ) (hq : 2 ≤ q) :
    1 / (q + 1) ≤ lam q / (1 + lam q) ∧ lam q ≤ 16 / q := by
  have h1 := one_le_Cq q hq
  have hU := (Cq_bounds_aux q hq 1 (one_tail_pos q hq)).2
  have hQ1 : Qp q 1 = 1 - (q ^ 1)⁻¹ := by simp [Qp]
  rw [hQ1, pow_one] at hU
  have hq0 : 0 < q := by linarith
  have hinv : q⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hq0 (by norm_num)]; linarith
  have hprod : 1 / 4 ≤ (1 - q⁻¹) * (1 - q⁻¹ / (q - 1)) := by
    have : q⁻¹ / (q - 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    nlinarith
  have hC4 : Cq q ≤ 4 := by
    refine le_trans hU ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hlam1 : 1 / q ≤ lam q := by
    unfold lam; apply div_le_div_of_nonneg_right _ hq0.le; nlinarith
  constructor
  · have hl0 : 0 < lam q := lt_of_lt_of_le (by positivity) hlam1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have : 1 ≤ lam q * q := by have := (div_le_iff₀ hq0).1 hlam1; linarith
    nlinarith
  · unfold lam; apply div_le_div_of_nonneg_right _ hq0.le; nlinarith [one_le_Cq q hq]
/-! ## Linear algebra: Section 2 equivalence, witnesses, Lemma 3.11 -/

section LinAlg

variable {K V V₂ : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V₂] [Module K V₂]

lemma finrank_map_add_inf_ker (B : Submodule K V) (f : V →ₗ[K] V₂) :
    finrank K (B.map f) + finrank K ↥(B ⊓ LinearMap.ker f) = finrank K B := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict B)
  rw [LinearMap.range_domRestrict] at h
  have hk : finrank K (LinearMap.ker (f.domRestrict B)) = finrank K ↥(B ⊓ LinearMap.ker f) := by
    rw [← Submodule.finrank_map_subtype_eq, LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
  rw [hk] at h; exact h

lemma exists_le_finrank_eq (S : Submodule K V) :
    ∀ t : ℕ, finrank K S + t ≤ finrank K V → ∃ W : Submodule K V, S ≤ W ∧ finrank K W = finrank K S + t := by
  intro t
  induction t generalizing S with
  | zero => intro _; exact ⟨S, le_rfl, rfl⟩
  | succ t ih =>
    intro h
    have hlt : S < ⊤ := by
      rw [lt_top_iff_ne_top]; intro hS
      rw [hS, finrank_top] at h; omega
    obtain ⟨v, -, hv⟩ := SetLike.exists_of_lt hlt
    have hfr := Submodule.finrank_sup_span_singleton hv
    obtain ⟨W, hW, hWr⟩ := ih (S ⊔ K ∙ v) (by omega)
    exact ⟨W, le_trans le_sup_left hW, by omega⟩

lemma exists_sub_finrank_eq (L : Submodule K V) (d : ℕ) (hd : d ≤ finrank K L) :
    ∃ U : Submodule K V, U ≤ L ∧ finrank K U = d := by
  obtain ⟨W, -, hW⟩ := exists_le_finrank_eq (⊥ : Submodule K L) d (by simpa using hd)
  refine ⟨W.map L.subtype, Submodule.map_subtype_le _ _, ?_⟩
  rw [Submodule.finrank_map_subtype_eq, hW]; simp

end LinAlg

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
lemma expandSpan_le {n k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F) {U W : Submodule F (Fin n → F)}
    (h : IsSubrep F T U W) : expandSpan F T U ≤ W :=
  sup_le h.1 (iSup_le h.2)

omit [Fintype F] [DecidableEq F] in
lemma isSubrep_expandSpan {n k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F)
    (U : Submodule F (Fin n → F)) : IsSubrep F T U (expandSpan F T U) :=
  ⟨le_sup_left, fun i => le_trans (le_iSup (fun i => U.map (Matrix.toLin' (T i))) i) le_sup_right⟩

omit [Fintype F] [DecidableEq F] in
/-- **Section 2.** A tuple is an `ε`-expander if and only if the quiver representation
`1_n, T_1, ..., T_k` has no subrepresentation of dimension vector `(d, e)` with `d ≤ n/2` and
`e < (1 + ε) d`. -/
theorem expander_iff_no_subrep {n k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F) (ε : ℝ) :
    IsExpander F T ε ↔ ∀ U W : Submodule F (Fin n → F), IsSubrep F T U W → 2 * finrank F U ≤ n →
      (1 + ε) * (finrank F U : ℝ) ≤ (finrank F W : ℝ) := by
  constructor
  · intro h U W hs hU
    refine le_trans (h U hU) ?_
    exact_mod_cast Submodule.finrank_mono (expandSpan_le T hs)
  · intro h U hU
    exact h U _ (isSubrep_expandSpan T U) hU

omit [Fintype F] [DecidableEq F] in
lemma le_LW_iff {n k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F) (U W : Submodule F (Fin n → F)) :
    U ≤ LW F T W ↔ IsSubrep F T U W := by
  unfold LW IsSubrep
  simp only [le_inf_iff, le_iInf_iff, Submodule.map_le_iff_le_comap]

omit [Fintype F] [DecidableEq F] in
/-- **Theorem 3.7, lower-bound direction.** A witness `W` (of dimension `d + r` with
`dim L_W ≥ d`) shows that the pair is not an `ε_opt`-expander (`n = 2d`, `d = F_{2j}`, `r = F_{2j-2}`). -/
theorem witness_not_expander (j : ℕ) (hj : 1 ≤ j)
    (T : Fin 2 → Matrix (Fin (2 * Nat.fib (2 * j))) (Fin (2 * Nat.fib (2 * j))) F)
    (hW : ∃ W : Submodule F (Fin (2 * Nat.fib (2 * j)) → F),
      finrank F W = Nat.fib (2 * j) + Nat.fib (2 * j - 2) ∧
        Nat.fib (2 * j) ≤ finrank F (LW F T W)) :
    ¬ IsExpander F T (epsOpt 2) := by
  obtain ⟨W, hWd, hL⟩ := hW
  obtain ⟨U, hUL, hUd⟩ := exists_sub_finrank_eq (LW F T W) _ hL
  intro hexp
  have h1 := hexp U (by omega)
  have h2 : finrank F (expandSpan F T U) ≤ finrank F W :=
    Submodule.finrank_mono (expandSpan_le T ((le_LW_iff T U W).1 hUL))
  obtain ⟨-, -, hpos, -, -⟩ := fib_factor j hj
  rw [hUd] at h1
  have h3 : (finrank F (expandSpan F T U) : ℝ) ≤ Nat.fib (2 * j) + Nat.fib (2 * j - 2) := by
    have h2' := (Nat.cast_le (α := ℝ)).2 h2
    rw [hWd] at h2'; push_cast at h2'; exact h2'
  nlinarith

omit [Fintype F] [DecidableEq F] in
/-- **Theorem 3.7, upper-bound direction.** If a pair (with `n = 2d`, `d = F_{2j}`, `r = F_{2j-2}`)
is not an `ε_opt`-expander, then either a violating `U` has `dim U < d`, or there is a witness. -/
theorem not_expander_cases_arch (j : ℕ) (hj : 1 ≤ j)
    (T : Fin 2 → Matrix (Fin (2 * Nat.fib (2 * j))) (Fin (2 * Nat.fib (2 * j))) F)
    (h : ¬ IsExpander F T (epsOpt 2)) :
    (∃ U : Submodule F (Fin (2 * Nat.fib (2 * j)) → F), finrank F U < Nat.fib (2 * j) ∧
        (finrank F (expandSpan F T U) : ℝ) < (1 + epsOpt 2) * finrank F U) ∨
      ∃ W : Submodule F (Fin (2 * Nat.fib (2 * j)) → F),
        finrank F W = Nat.fib (2 * j) + Nat.fib (2 * j - 2) ∧
          Nat.fib (2 * j) ≤ finrank F (LW F T W) := by
  unfold IsExpander at h
  push Not at h
  obtain ⟨U, hU, hlt⟩ := h
  rcases Nat.lt_or_ge (finrank F U) (Nat.fib (2 * j)) with hd | hd
  · exact Or.inl ⟨U, hd, hlt⟩
  · right
    have hUd : finrank F U = Nat.fib (2 * j) := by omega
    obtain ⟨-, -, -, hlt1, -⟩ := fib_factor j hj
    have hS : finrank F (expandSpan F T U) ≤ Nat.fib (2 * j) + Nat.fib (2 * j - 2) := by
      rw [hUd] at hlt
      have : (finrank F (expandSpan F T U) : ℝ) < Nat.fib (2 * j) + Nat.fib (2 * j - 2) + 1 := by
        linarith
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
    have hrd := fib_r_le j hj
    have hV : finrank F (Fin (2 * Nat.fib (2 * j)) → F) = 2 * Nat.fib (2 * j) := Module.finrank_fin_fun F
    obtain ⟨W, hSW, hW⟩ := exists_le_finrank_eq (expandSpan F T U)
      (Nat.fib (2 * j) + Nat.fib (2 * j - 2) - finrank F (expandSpan F T U)) (by omega)
    refine ⟨W, by omega, ?_⟩
    have hsub : IsSubrep F T U W :=
      ⟨le_trans le_sup_left hSW, fun i => le_trans ((isSubrep_expandSpan T U).2 i) hSW⟩
    have := Submodule.finrank_mono ((le_LW_iff T U W).2 hsub)
    omega

omit [Fintype F] [DecidableEq F] in
/-- **Lemma 3.11.** Let `W, W'` be witnesses of dimension `m = d + r` with `dim L_W, dim L_{W'} ≥ d`,
and let `c = m - dim (W ∩ W')` (the codimension of `W ∩ W'` in `W`). Then
`dim (L_W ∩ L_{W'}) ≥ d - 3c`. -/
theorem lemma_intersection {n : ℕ} (T : Fin 2 → Matrix (Fin n) (Fin n) F)
    (W W' : Submodule F (Fin n → F)) (d m : ℕ) (hW : finrank F W = m) (hW' : finrank F W' = m)
    (_hL : d ≤ finrank F (LW F T W)) (hL' : d ≤ finrank F (LW F T W')) :
    (d : ℤ) - 3 * ((m : ℤ) - finrank F ↥(W ⊓ W')) ≤ finrank F ↥(LW F T W ⊓ LW F T W') := by
  set L := LW F T W
  set L' := LW F T W'
  -- the map to `(F^n / W)` along `T_i`
  let g : Fin 2 → (Fin n → F) →ₗ[F] (Fin n → F) ⧸ W := fun i => W.mkQ ∘ₗ Matrix.toLin' (T i)
  have hL'W' : L' ≤ W' := inf_le_left
  have hTL' : ∀ i, ∀ x ∈ L', Matrix.toLin' (T i) x ∈ W' := by
    intro i x hx
    have := ((le_LW_iff T L' W').1 le_rfl).2 i
    exact this ⟨x, hx, rfl⟩
  -- `dim (W'.map mkQ) = m - dim (W ∩ W')`
  have hQ := finrank_map_add_inf_ker W' W.mkQ
  rw [Submodule.ker_mkQ, hW', inf_comm] at hQ
  -- bound for each kernel step
  have hstep : ∀ i, ∀ B : Submodule F (Fin n → F), B ≤ L' →
      finrank F B ≤ finrank F (W'.map W.mkQ) + finrank F ↥(B ⊓ LinearMap.ker (g i)) := by
    intro i B hB
    have h1 := finrank_map_add_inf_ker B (g i)
    have h2 : B.map (g i) ≤ W'.map W.mkQ := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hTL' i x (hB hx), rfl⟩
    have := Submodule.finrank_mono h2
    omega
  have hA : finrank F L' + m + finrank F ↥(W ⊓ W') ≤ finrank F ↥(L' ⊓ W) + 2 * m := by
    have e1 := Submodule.finrank_sup_add_finrank_inf_eq L' W
    have e2 := Submodule.finrank_sup_add_finrank_inf_eq W' W
    have e3 : finrank F ↥(L' ⊔ W) ≤ finrank F ↥(W' ⊔ W) :=
      Submodule.finrank_mono (sup_le_sup_right hL'W' W)
    rw [inf_comm W' W, hW, hW'] at e2
    rw [hW] at e1
    omega
  set A := L' ⊓ W with hAdef
  set B := A ⊓ LinearMap.ker (g 0) with hBdef
  set C := B ⊓ LinearMap.ker (g 1) with hCdef
  have hAL : A ≤ L' := inf_le_left
  have hBL : B ≤ L' := le_trans inf_le_left hAL
  have s1 : finrank F A ≤ finrank F (W'.map W.mkQ) + finrank F B := hstep 0 A hAL
  have s2 : finrank F B ≤ finrank F (W'.map W.mkQ) + finrank F C := hstep 1 B hBL
  have hCL : C ≤ L ⊓ L' := by
    intro x hx
    have hxB : x ∈ B := hx.1
    have hxA : x ∈ A := hxB.1
    have hx0 : g 0 x = 0 := hxB.2
    have hx1 : g 1 x = 0 := hx.2
    refine ⟨?_, hAL hxA⟩
    have hxW : x ∈ W := hxA.2
    show x ∈ W ⊓ ⨅ i, W.comap (Matrix.toLin' (T i))
    refine ⟨hxW, Submodule.mem_iInf _ |>.2 fun i => ?_⟩
    rw [Submodule.mem_comap]
    fin_cases i
    · simpa [g, Submodule.Quotient.mk_eq_zero] using hx0
    · simpa [g, Submodule.Quotient.mk_eq_zero] using hx1
  have hfin := Submodule.finrank_mono hCL
  omega
/-! ## Remarks 3.5 and 3.6 -/

/-- **Remark 3.5, first part.** If `{ε_opt d} ≥ 1/√d` (that is, `d ∈ A`), then
`d {ε_opt d} ≥ √d`; so the condition of Theorem 3.4 holds along any sequence of even dimensions
`n_i = 2 d_i` with `d_i ∈ A` and `d_i → ∞`. -/
theorem remark_3_5_A (k : ℕ) (d : ℕ) (hd : 1 ≤ d)
    (hA : 1 / Real.sqrt d ≤ Int.fract (epsOpt k * d)) :
    Real.sqrt d ≤ (d : ℝ) * Int.fract (epsOpt k * d) := by
  have hpos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (by positivity)
  have h1 : (d : ℝ) * (1 / Real.sqrt d) = Real.sqrt d := by
    field_simp; linarith [hsq]
  calc Real.sqrt d = (d : ℝ) * (1 / Real.sqrt d) := h1.symm
    _ ≤ (d : ℝ) * Int.fract (epsOpt k * d) :=
        mul_le_mul_of_nonneg_left hA (by positivity)

/-- **Remark 3.5, consequence.** Along a sequence `d_i ∈ A` tending to infinity, the condition
`d_i {ε_opt d_i} → ∞` of Theorem 3.4 holds. -/
theorem remark_3_5_tendsto (k : ℕ) (dseq : ℕ → ℕ) (hd : Filter.Tendsto dseq Filter.atTop Filter.atTop)
    (hA : ∀ i, 1 ≤ dseq i ∧ 1 / Real.sqrt (dseq i) ≤ Int.fract (epsOpt k * dseq i)) :
    Filter.Tendsto (fun i => (dseq i : ℝ) * Int.fract (epsOpt k * dseq i)) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun i => Real.sqrt (dseq i)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hd)
  exact Filter.tendsto_atTop_mono (fun i => remark_3_5_A k (dseq i) (hA i).1 (hA i).2) h1

/-- **Remark 3.6 (footnote).** For any real `ξ`: if `d {ξ d} ≤ C < 1/2` with `d ≥ 1`, then
`r/d` with `r = ⌊ξ d⌋` is a convergent of the continued fraction of `ξ` (Legendre's theorem). -/
theorem remark_3_6_legendre (ξ C : ℝ) (hC : C < 1 / 2) (d : ℕ) (hd : 1 ≤ d)
    (h : (d : ℝ) * Int.fract (ξ * d) ≤ C) :
    ∃ m, ((⌊ξ * d⌋ : ℚ) / d) = Real.convergent ξ m := by
  apply Real.exists_rat_eq_convergent
  set qq : ℚ := (⌊ξ * d⌋ : ℚ) / d with hqq
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : (qq.den : ℝ) ≤ d := by
    have h1 : ((Rat.divInt ⌊ξ * d⌋ (d : ℤ)).den : ℤ) ∣ (d : ℤ) := Rat.den_dvd _ _
    have h2 : Rat.divInt ⌊ξ * d⌋ (d : ℤ) = qq := by
      rw [hqq, Rat.divInt_eq_div]; push_cast; rfl
    rw [h2] at h1
    have := Int.le_of_dvd (by exact_mod_cast hd) h1
    exact_mod_cast this
  have hdenpos : (0 : ℝ) < qq.den := by exact_mod_cast qq.den_pos
  have hval : ξ - (qq : ℝ) = Int.fract (ξ * d) / d := by
    rw [hqq, Int.fract]; push_cast; field_simp
  have hfr : 0 ≤ Int.fract (ξ * d) := Int.fract_nonneg _
  rw [hval, abs_of_nonneg (by positivity)]
  have hC0 : 0 ≤ C := le_trans (by positivity) h
  have key : Int.fract (ξ * d) / d ≤ C / (d : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hdpos (by positivity)]; nlinarith
  calc Int.fract (ξ * d) / d ≤ C / (d : ℝ) ^ 2 := key
    _ < 1 / (2 * (d : ℝ) ^ 2) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos hdpos]
    _ ≤ 1 / (2 * (qq.den : ℝ) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (qq.den : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ hdenpos.le hden 2
        linarith
end JezernikReineke2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open JezernikReineke2026 in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] (j : ℕ) (hj : 1 ≤ j)
    (T : Fin 2 → Matrix (Fin (2 * Nat.fib (2 * j))) (Fin (2 * Nat.fib (2 * j))) F)
    (h : ¬ IsExpander F T (epsOpt 2)) :
    (∃ U : Submodule F (Fin (2 * Nat.fib (2 * j)) → F), finrank F U < Nat.fib (2 * j) ∧
        (finrank F (expandSpan F T U) : ℝ) < (1 + epsOpt 2) * finrank F U) ∨
      ∃ W : Submodule F (Fin (2 * Nat.fib (2 * j)) → F),
        finrank F W = Nat.fib (2 * j) + Nat.fib (2 * j - 2) ∧
          Nat.fib (2 * j) ≤ finrank F (LW F T W) := by
  apply JezernikReineke2026.not_expander_cases_arch <;> assumption
