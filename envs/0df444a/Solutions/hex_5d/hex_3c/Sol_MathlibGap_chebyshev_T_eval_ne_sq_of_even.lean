-- Prove2me | solution 1 for MathlibGap.chebyshev_T_eval_ne_sq_of_even
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-29T23:48:50.880148+00:00
-- url     : https://prove2.me/submissions/1c834005-f358-4f41-82c2-9108d286e7aa

import Mathlib
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
Elementary proof that `T_n(a)` is not a square for `4 ∣ a`, `n > 1`, `n` coprime to 6. The even square
case `a = b ^ 2` is part of Ljunggren's 1942 theorem on `x ^ 4 - D y ^ 2 = 1`.

Write `n = ε + 3 ^ c * q` with `ε = ±1`, `c ≥ 1`, `3 ∤ q`, and put `k = 3 ^ c`, `M = 2 T_k(a) + 1`. Modulo `M`
the sequence `T` has period `3k`, so `T_n ≡ T_{k+1}` or `T_{k-1}`. Let `V_r` be the integers with
`T_{2r+1} = (a + 1) V_r ^ 2 - 1` and `k = 2r + 1`. Then `T_{k±1} ≡ -(a + 1) V_r V_{r∓1} (mod M)`, and quadratic
reciprocity with `D = 4 a ^ 2 - 3` evaluates the Jacobi symbol to `-1` for `k ≡ 3, 9 (mod 24)`,
which every `3 ^ c` satisfies.
-/

open Polynomial Polynomial.Chebyshev

namespace SqCheb

/-- `T_n(a)`. -/
noncomputable def tr (a n : ℤ) : ℤ := (T ℤ n).eval a

lemma tr_zero (a : ℤ) : tr a 0 = 1 := by simp [tr]
lemma tr_one (a : ℤ) : tr a 1 = a := by simp [tr]
lemma tr_neg (a n : ℤ) : tr a (-n) = tr a n := by simp [tr, T_neg]
lemma tr_product (a m n : ℤ) : 2 * tr a m * tr a n = tr a (m + n) + tr a (m - n) := by
  simpa [tr] using congrArg (Polynomial.eval a) (T_mul_T ℤ m n)
lemma tr_step (a n : ℤ) : tr a (n + 2) = 2 * a * tr a (n + 1) - tr a n := by
  have := tr_product a (n + 1) 1
  rw [tr_one, show n + 1 + 1 = n + 2 by ring, show n + 1 - 1 = n by ring] at this
  linarith

/-- Coordinates of the odd powers of `√((a+1)/2) + √((a-1)/2)`, `a = d + 1`. -/
def VW (d : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | r + 1 => ((d + 1) * (VW d r).1 + d * (VW d r).2, (d + 2) * (VW d r).1 + (d + 1) * (VW d r).2)

def V (d r : ℕ) : ℕ := (VW d r).1
def W (d r : ℕ) : ℕ := (VW d r).2

lemma V_succ (d r : ℕ) : V d (r + 1) = (d + 1) * V d r + d * W d r := rfl
lemma W_succ (d r : ℕ) : W d (r + 1) = (d + 2) * V d r + (d + 1) * W d r := rfl
lemma V_zero (d : ℕ) : V d 0 = 1 := rfl
lemma W_zero (d : ℕ) : W d 0 = 1 := rfl

lemma V_pos (d r : ℕ) : 0 < V d r := by
  induction r with
  | zero => simp [V_zero]
  | succ r ih => rw [V_succ]; positivity

lemma V_add_two (d r : ℕ) : (V d (r + 2) : ℤ) = 2 * (d + 1) * V d (r + 1) - V d r := by
  rw [V_succ d (r + 1), W_succ, V_succ]; push_cast; ring

lemma norm_eq (d r : ℕ) : ((d : ℤ) + 2) * V d r ^ 2 - d * W d r ^ 2 = 2 := by
  induction r with
  | zero => simp [V_zero, W_zero]
  | succ r ih => rw [V_succ, W_succ]; push_cast; linear_combination ih

lemma tr_odd (d r : ℕ) :
    tr (d + 1) (2 * r + 1) = (d + 2) * V d r ^ 2 - 1 ∧
    tr (d + 1) (2 * r + 2) = (d + 1) * tr (d + 1) (2 * r + 1) + d * (d + 2) * V d r * W d r := by
  induction r with
  | zero =>
    have h := tr_step (d + 1) 0
    simp only [zero_add, tr_zero, tr_one] at h
    simp only [Nat.cast_zero, mul_zero, zero_add, V_zero, W_zero, tr_one, h]
    push_cast; constructor <;> ring
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih
    have s1 := tr_step (d + 1) (2 * r + 1)
    have s2 := tr_step (d + 1) (2 * r + 2)
    rw [show (2 * r + 1 + 2 : ℤ) = 2 * r + 3 by ring, show (2 * r + 1 + 1 : ℤ) = 2 * r + 2 by ring] at s1
    rw [show (2 * r + 2 + 2 : ℤ) = 2 * r + 4 by ring, show (2 * r + 2 + 1 : ℤ) = 2 * r + 3 by ring] at s2
    have hn := norm_eq d r
    push_cast
    rw [show (2 * ((r : ℤ) + 1) + 1) = 2 * r + 3 by ring, show (2 * ((r : ℤ) + 1) + 2) = 2 * r + 4 by ring]
    rw [V_succ, W_succ]
    push_cast
    constructor
    · rw [s1, h2, h1]; linear_combination ((d : ℤ) * (d + 2)) * hn
    · rw [s2, s1, h2, h1]; linear_combination ((d : ℤ) * (d + 2) * 2 * (d + 1) - d * (d + 2) * (d + 1)) * hn

/-- Modulo `2 T_k + 1` the sequence `T` has period `3k`. -/
lemma period (a k i : ℤ) : 2 * tr a k + 1 ∣ tr a (i + 3 * k) - tr a i := by
  have h1 := tr_product a (i + k) k
  have h2 := tr_product a (i + 2 * k) k
  rw [show i + k + k = i + 2 * k by ring, show i + k - k = i by ring] at h1
  rw [show i + 2 * k + k = i + 3 * k by ring, show i + 2 * k - k = i + k by ring] at h2
  exact ⟨tr a (i + 2 * k) - tr a (i + k), by linear_combination (-1 : ℤ) * h2 + h1⟩

lemma period_mul (a k i : ℤ) (j : ℤ) : 2 * tr a k + 1 ∣ tr a (i + 3 * k * j) - tr a i := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    have := period a k (i + 3 * k * j)
    rw [show i + 3 * k * j + 3 * k = i + 3 * k * (j + 1) by ring] at this
    simpa using dvd_add this ih
  | pred j ih =>
    have := period a k (i + 3 * k * (-j - 1))
    rw [show i + 3 * k * (-j - 1) + 3 * k = i + 3 * k * (-j) by ring] at this
    have := dvd_sub ih this
    simpa using this

/-- `V` modulo 8 has period four. -/
lemma V_mod_eight {d : ℕ} (hd : d % 4 = 3) (r : ℕ) :
    (V d (4 * r) % 8 = 1 ∧ V d (4 * r + 1) % 8 = 7) ∧
    (V d (4 * r + 2) % 8 = 7 ∧ V d (4 * r + 3) % 8 = 1) := by
  have step : ∀ s x y, V d s % 8 = x → V d (s + 1) % 8 = y → ((V d (s + 2) + V d s : ℕ) : ℤ) =
      2 * (d + 1) * V d (s + 1) := by
    intro s x y _ _; push_cast; linarith [V_add_two d s]
  have next : ∀ s, (V d (s + 2) + V d s) % 8 = 0 := by
    intro s
    obtain ⟨q, hq⟩ : ∃ q, d + 1 = 4 * q := ⟨(d + 1) / 4, by omega⟩
    have h := V_add_two d s
    have h' : V d (s + 2) + V d s = 2 * (d + 1) * V d (s + 1) := by zify; linarith
    rw [h', hq, show 2 * (4 * q) * V d (s + 1) = 8 * (q * V d (s + 1)) by ring]; omega
  induction r with
  | zero =>
    have e0 : V d 0 = 1 := rfl
    have e1 : V d 1 = 2 * d + 1 := by rw [V_succ, V_zero, W_zero]; ring
    have := next 0; have := next 1
    norm_num at *; omega
  | succ r ih =>
    have := next (4 * r + 2); have := next (4 * r + 3); have := next (4 * r + 4); have := next (4 * r + 5)
    rw [show 4 * (r + 1) = 4 * r + 4 by ring]
    simp only [Nat.add_assoc] at *
    norm_num at *; omega

lemma V_mod_d (d r : ℕ) : V d r ≡ 1 [MOD d] := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [V_succ, show (d + 1) * V d r + d * W d r = V d r + d * (V d r + W d r) by ring]
    exact (Nat.add_mul_mod_self_left _ _ _).trans ih

/-- `V` modulo `D = 4a² - 3`: antiperiod six. -/
lemma V_mod_D (d r : ℕ) : ((4 * d ^ 2 + 8 * d + 1 : ℕ) : ℤ) ∣ V d (r + 6) + V d r := by
  have h := fun i => V_add_two d (r + i)
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [Nat.add_assoc] at *
  norm_num at *
  refine ⟨2 * (d + 1) * (4 * (d + 1) ^ 2 - 1) * V d (r + 1) - 4 * (d + 1) ^ 2 * V d r, ?_⟩
  rw [h4, h3, h2, h1, h0]; ring

lemma V_mod_D_mul (d r j : ℕ) : ((4 * d ^ 2 + 8 * d + 1 : ℕ) : ℤ) ∣ V d (12 * j + r) - V d r := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := V_mod_D d (12 * j + r); have h2 := V_mod_D d (12 * j + r + 6)
    rw [show 12 * j + r + 6 + 6 = 12 * (j + 1) + r by ring] at h2
    have := dvd_add (dvd_sub h2 h1) ih
    have e : (V d (12 * (j + 1) + r) - V d r : ℤ) = (V d (12 * (j + 1) + r) + V d (12 * j + r + 6)) - (V d (12 * j + r + 6) + V d (12 * j + r)) + (V d (12 * j + r) - V d r) := by ring
    rw [e]; exact this

lemma V_prev (d r : ℕ) : (V d r : ℤ) = (d + 1) * V d (r + 1) - d * W d (r + 1) := by
  rw [V_succ, W_succ]; push_cast; ring

lemma V_mul (d r : ℕ) : (V d (r + 2) : ℤ) * V d r =
    (4 * d ^ 2 + 8 * d + 1) * V d (r + 1) ^ 2 - 2 * d * (2 * (d + 2) * V d (r + 1) ^ 2 - 1) := by
  rw [V_prev d r, V_succ d (r + 1)]
  push_cast
  linear_combination (d : ℤ) * norm_eq d (r + 1)

lemma V_coprime (d r : ℕ) : Nat.Coprime (V d (r + 1)) (V d r) := by
  induction r with
  | zero => simp [V_zero]
  | succ r ih =>
    have h : V d (r + 2) + V d r = 2 * (d + 1) * V d (r + 1) := by zify; linarith [V_add_two d r]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd' fun p _ hp1 hp2 => ?_)
    have : p ∣ V d r := (Nat.dvd_add_right hp2).mp (h ▸ hp1.mul_left _)
    exact ih ▸ Nat.dvd_gcd hp1 this

/-- The Jacobi symbol computation, with everything the sequences contribute as hypotheses. -/
lemma core {d v G : ℕ} {x : ℤ} {ε : ℤ} (hd : d % 4 = 3) (hv : v % 2 = 1) (hG : G % 8 = 1 ∨ G % 8 = 7)
    (hcop : Nat.Coprime v G) (hGd : G ≡ 1 [MOD d])
    (hrel : (G : ℤ) ∣ 2 * d * (2 * (d + 2) * v ^ 2 - 1) - (4 * d ^ 2 + 8 * d + 1) * v ^ 2)
    (hx : (2 * (d + 2) * v ^ 2 - 1 : ℤ) ∣ x + (d + 2) * v * G)
    (hD : jacobiSym G (4 * d ^ 2 + 8 * d + 1) = ε)
    (hsign : (ZMod.χ₄ v : ℤ) * ZMod.χ₄ G * ε = -1) :
    jacobiSym x (2 * (d + 2) * v ^ 2 - 1) = -1 := by
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = 2 * (d + 2) * v ^ 2 := by
    refine ⟨2 * (d + 2) * v ^ 2 - 1, ?_⟩
    have : 0 < v := by omega
    have : 0 < 2 * (d + 2) * v ^ 2 := by positivity
    omega
  have hmZ : (m : ℤ) = 2 * (d + 2) * v ^ 2 - 1 := by
    have : ((m + 1 : ℕ) : ℤ) = ((2 * (d + 2) * v ^ 2 : ℕ) : ℤ) := by rw [hm]
    push_cast at this; linarith
  have hmN : 2 * (d + 2) * v ^ 2 - 1 = m := by omega
  rw [hmN]
  rw [← hmZ] at hx hrel
  have hm8 : m % 8 = 1 := by
    have hv8 : v ^ 2 % 8 = 1 := by
      have : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
      rcases this with h | h | h | h <;> simp [Nat.pow_mod, h]
    have : (m + 1) % 8 = 2 := by
      rw [hm, Nat.mul_mod, hv8]; omega
    omega
  have hmo : Odd m := Nat.odd_iff.mpr (by omega)
  have hGo : Odd G := Nat.odd_iff.mpr (by omega)
  have hvo : Odd v := Nat.odd_iff.mpr hv
  have hdo : Odd d := Nat.odd_iff.mpr (by omega)
  have neg1 : jacobiSym (-1) m = 1 := by
    rw [jacobiSym.at_neg_one hmo, ZMod.χ₄_nat_one_mod_four (by omega)]
  have e1 : jacobiSym x m = jacobiSym (-1) m * jacobiSym (d + 2 : ℕ) m * jacobiSym v m * jacobiSym G m := by
    rw [← jacobiSym.mul_left, ← jacobiSym.mul_left, ← jacobiSym.mul_left]
    apply jacobiSym.mod_left'
    apply Int.ModEq.symm
    refine (Int.modEq_iff_dvd).mpr ?_
    convert hx using 1; push_cast; ring
  have cong : ∀ q : ℕ, q ∣ m + 1 → jacobiSym (m : ℤ) q = jacobiSym (-1) q := by
    intro q hq
    apply jacobiSym.mod_left'
    apply Int.ModEq.symm
    refine (Int.modEq_iff_dvd).mpr ?_
    have := Int.natCast_dvd_natCast.mpr hq
    push_cast at this; simpa using this
  have e2 : jacobiSym (d + 2 : ℕ) m = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) (by omega),
      cong _ (hm ▸ ⟨2 * v ^ 2, by ring⟩), jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_one_mod_four (by omega)]
  have e3 : jacobiSym v m = ZMod.χ₄ v := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hvo (by omega),
      cong _ (hm ▸ ⟨2 * (d + 2) * v, by ring⟩), jacobiSym.at_neg_one hvo]
  have e4 : jacobiSym G m = jacobiSym m G :=
    jacobiSym.quadratic_reciprocity_one_mod_four' hGo (by omega)
  have two : jacobiSym 2 G = 1 := by
    rw [jacobiSym.at_two hGo, ZMod.χ₈_nat_eq_if_mod_eight]
    rcases hG with h | h <;> simp [h] <;> omega
  have dG : jacobiSym d G = ZMod.χ₄ G := by
    have hone : jacobiSym (G : ℤ) d = 1 := by
      have : jacobiSym (G : ℤ) d = jacobiSym 1 d := by
        apply jacobiSym.mod_left'
        exact_mod_cast (Int.natCast_modEq_iff.mpr hGd)
      rw [this, jacobiSym.one_left]
    rcases hG with h | h
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four' hdo (by omega), hone,
        ZMod.χ₄_nat_one_mod_four (by omega)]
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four hd (by omega), hone,
        ZMod.χ₄_nat_three_mod_four (by omega)]
  have e5 : jacobiSym 2 G * jacobiSym d G * jacobiSym m G =
      jacobiSym (4 * d ^ 2 + 8 * d + 1 : ℕ) G * jacobiSym (v ^ 2 : ℤ) G := by
    rw [← jacobiSym.mul_left, ← jacobiSym.mul_left, ← jacobiSym.mul_left]
    apply jacobiSym.mod_left'
    refine (Int.modEq_iff_dvd).mpr ?_
    have e : ((4 * d ^ 2 + 8 * d + 1 : ℕ) : ℤ) * (v : ℤ) ^ 2 - 2 * d * m = -(2 * d * m - (4 * d ^ 2 + 8 * d + 1) * v ^ 2) := by push_cast; ring
    rw [e]; exact (dvd_neg).mpr hrel
  have sqv : jacobiSym (v ^ 2 : ℤ) G = 1 := jacobiSym.sq_one' (by simpa using hcop)
  have DG : jacobiSym (4 * d ^ 2 + 8 * d + 1 : ℕ) G = ε := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hGo]
    exact_mod_cast hD
  have hG4 : (ZMod.χ₄ G : ℤ) * ZMod.χ₄ G = 1 := by
    rcases hG with h | h
    · rw [ZMod.χ₄_nat_one_mod_four (by omega)]; rfl
    · rw [ZMod.χ₄_nat_three_mod_four (by omega)]; rfl
  rw [e1, neg1, e2, e3, e4]
  rw [two, dG, sqv, DG] at e5
  have : jacobiSym m G = ZMod.χ₄ G * ε := by
    calc jacobiSym m G = (ZMod.χ₄ G * ZMod.χ₄ G) * jacobiSym m G := by rw [hG4, one_mul]
      _ = ZMod.χ₄ G * ε := by linear_combination (ZMod.χ₄ G : ℤ) * e5
  rw [this]; linear_combination hsign

lemma V_values (d : ℕ) : V d 0 = 1 ∧ V d 1 = 2 * d + 1 ∧
    (V d 2 : ℤ) = 4 * d ^ 2 + 6 * d + 1 ∧
    (V d 3 : ℤ) = 2 * (d + 1) * (4 * d ^ 2 + 6 * d + 1) - (2 * d + 1) ∧
    (V d 5 : ℤ) = 2 * (d + 1) * V d 4 - V d 3 ∧ (V d 4 : ℤ) = 2 * (d + 1) * V d 3 - V d 2 := by
  have e1 : V d 1 = 2 * d + 1 := by rw [V_succ, V_zero, W_zero]; ring
  have h0 := V_add_two d 0; have h1 := V_add_two d 1; have h2 := V_add_two d 2; have h3 := V_add_two d 3
  norm_num at h0 h1 h2 h3
  rw [e1, V_zero] at h0
  push_cast at h0
  refine ⟨V_zero d, e1, by rw [h0]; ring, ?_, h3, h2⟩
  rw [h1, h0, e1]; push_cast; ring

/-- The symbols `(V_s | D)` at the four residues needed. -/
lemma V_symbol_D {d : ℕ} (hd : d % 4 = 3) (j : ℕ) :
    jacobiSym (V d (12 * j)) (4 * d ^ 2 + 8 * d + 1) = 1 ∧
    jacobiSym (V d (12 * j + 2)) (4 * d ^ 2 + 8 * d + 1) = -1 ∧
    jacobiSym (V d (12 * j + 3)) (4 * d ^ 2 + 8 * d + 1) = -1 ∧
    jacobiSym (V d (12 * j + 5)) (4 * d ^ 2 + 8 * d + 1) = 1 := by
  obtain ⟨v0, v1, v2, v3, v5, v4⟩ := V_values d
  have hD8 : (4 * d ^ 2 + 8 * d + 1) % 8 = 5 := by
    have : d ^ 2 % 2 = 1 := by rw [Nat.pow_mod]; simp [show d % 2 = 1 by omega]
    omega
  have hDo : Odd (4 * d ^ 2 + 8 * d + 1) := Nat.odd_iff.mpr (by omega)
  have neg1 : jacobiSym (-1) (4 * d ^ 2 + 8 * d + 1) = 1 := by
    rw [jacobiSym.at_neg_one hDo, ZMod.χ₄_nat_one_mod_four (by omega)]
  have two : jacobiSym 2 (4 * d ^ 2 + 8 * d + 1) = -1 := by
    rw [jacobiSym.at_two hDo, ZMod.χ₈_nat_eq_if_mod_eight]; simp [hD8]; omega
  have dD : jacobiSym d (4 * d ^ 2 + 8 * d + 1) = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) (by omega)]
    have : jacobiSym ((4 * d ^ 2 + 8 * d + 1 : ℕ) : ℤ) d = jacobiSym 1 d := by
      apply jacobiSym.mod_left'
      refine (Int.modEq_iff_dvd).mpr ⟨-(4 * d + 8), by push_cast; ring⟩
    rw [this, jacobiSym.one_left]
  have key : ∀ (s : ℕ) (y : ℤ), ((4 * d ^ 2 + 8 * d + 1 : ℕ) : ℤ) ∣ V d s - y →
      jacobiSym (V d (12 * j + s)) (4 * d ^ 2 + 8 * d + 1) = jacobiSym y (4 * d ^ 2 + 8 * d + 1) := by
    intro s y hy
    apply jacobiSym.mod_left'
    apply Int.ModEq.symm
    refine (Int.modEq_iff_dvd).mpr ?_
    have e : (V d (12 * j + s) : ℤ) - y = (V d (12 * j + s) - V d s) + (V d s - y) := by ring
    rw [e]; exact dvd_add (V_mod_D_mul d s j) hy
  have m2d : jacobiSym (-1 * 2 * d) (4 * d ^ 2 + 8 * d + 1) = -1 := by
    rw [jacobiSym.mul_left, jacobiSym.mul_left, neg1, two, dD]; rfl
  have p2d : jacobiSym (2 * d) (4 * d ^ 2 + 8 * d + 1) = -1 := by
    rw [jacobiSym.mul_left, two, dD]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 12 * j = 12 * j + 0 by ring, key 0 1 (by rw [v0]; simp), jacobiSym.one_left]
  · rw [key 2 _ ?_, m2d]
    exact ⟨1, by rw [v2]; push_cast; ring⟩
  · rw [key 3 _ ?_, p2d]
    exact ⟨2 * d + 1, by rw [v3]; push_cast; ring⟩
  · rw [key 5 (-1) ?_, neg1]
    exact ⟨2 * (d + 1) * (4 * d ^ 2 + 6 * d + 1), by rw [v5, v4, v3, v2]; push_cast; ring⟩

/-- `T_{k±1}(a)` is a nonresidue modulo `2 T_k(a) + 1` for `k ≡ 3, 9 (mod 24)`. -/
lemma symbol {d r : ℕ} (hd : d % 4 = 3) (hr : r % 12 = 1 ∨ r % 12 = 4) :
    jacobiSym (tr (d + 1) (2 * r + 2)) (2 * (d + 2) * V d r ^ 2 - 1) = -1 ∧
    jacobiSym (tr (d + 1) (2 * r)) (2 * (d + 2) * V d r ^ 2 - 1) = -1 := by
  obtain ⟨R, rfl⟩ : ∃ R, r = R + 1 := ⟨r - 1, by omega⟩
  obtain ⟨ht, ht2⟩ := tr_odd d (R + 1)
  have hstep := tr_step (d + 1) (2 * (R + 1 : ℕ))
  have hprev := V_prev d R
  have hnext : (V d (R + 2) : ℤ) = (d + 1) * V d (R + 1) + d * W d (R + 1) := by
    rw [V_succ d (R + 1)]; push_cast; ring
  have hmul := V_mul d R
  have hcop := V_coprime d R
  have hcop' := V_coprime d (R + 1)
  -- the two divisibility facts
  have dplus : (2 * (d + 2) * (V d (R + 1) : ℤ) ^ 2 - 1) ∣
      tr (d + 1) (2 * (R + 1 : ℕ) + 2) + (d + 2) * V d (R + 1) * V d R :=
    ⟨d + 1, by rw [ht2, ht, hprev]; ring⟩
  have dminus : (2 * (d + 2) * (V d (R + 1) : ℤ) ^ 2 - 1) ∣
      tr (d + 1) (2 * (R + 1 : ℕ)) + (d + 2) * V d (R + 1) * V d (R + 2) :=
    ⟨d + 1, by
      have : tr (d + 1) (2 * (R + 1 : ℕ)) = 2 * (d + 1) * tr (d + 1) (2 * (R + 1 : ℕ) + 1) -
        tr (d + 1) (2 * (R + 1 : ℕ) + 2) := by linarith
      rw [this, ht2, ht, hnext]; ring⟩
  have rel1 : (V d R : ℤ) ∣ 2 * d * (2 * (d + 2) * (V d (R + 1) : ℤ) ^ 2 - 1) -
      (4 * d ^ 2 + 8 * d + 1) * (V d (R + 1) : ℤ) ^ 2 := ⟨-V d (R + 2), by linarith⟩
  have rel2 : (V d (R + 2) : ℤ) ∣ 2 * d * (2 * (d + 2) * (V d (R + 1) : ℤ) ^ 2 - 1) -
      (4 * d ^ 2 + 8 * d + 1) * (V d (R + 1) : ℤ) ^ 2 := ⟨-V d R, by linarith⟩
  rcases hr with hr | hr
  · obtain ⟨j, rfl⟩ : ∃ j, R = 12 * j := ⟨R / 12, by omega⟩
    obtain ⟨s0, s2, s3, s5⟩ := V_symbol_D hd j
    obtain ⟨⟨m0, m1⟩, m2, m3⟩ := V_mod_eight hd (3 * j)
    rw [show 4 * (3 * j) = 12 * j by ring] at m0 m1 m2 m3
    constructor
    · refine core hd (by omega) (Or.inl m0) hcop (V_mod_d d _) rel1 dplus s0 ?_
      rw [ZMod.χ₄_nat_three_mod_four (by omega), ZMod.χ₄_nat_one_mod_four (by omega)]; rfl
    · refine core hd (by omega) (Or.inr m2) hcop'.symm (V_mod_d d _) rel2 dminus s2 ?_
      rw [ZMod.χ₄_nat_three_mod_four (by omega), ZMod.χ₄_nat_three_mod_four (by omega)]; rfl
  · obtain ⟨j, rfl⟩ : ∃ j, R = 12 * j + 3 := ⟨R / 12, by omega⟩
    obtain ⟨s0, s2, s3, s5⟩ := V_symbol_D hd j
    obtain ⟨⟨m0, m1⟩, m2, m3⟩ := V_mod_eight hd (3 * j)
    obtain ⟨⟨m4, m5⟩, m6, m7⟩ := V_mod_eight hd (3 * j + 1)
    rw [show 4 * (3 * j) = 12 * j by ring] at m0 m1 m2 m3
    rw [show 4 * (3 * j + 1) = 12 * j + 3 + 1 by ring] at m4 m5 m6 m7
    constructor
    · refine core hd (by omega) (Or.inl m3) hcop (V_mod_d d _) rel1 dplus s3 ?_
      rw [ZMod.χ₄_nat_one_mod_four (by omega), ZMod.χ₄_nat_one_mod_four (by omega)]; rfl
    · refine core hd (by omega) (Or.inr m5) hcop'.symm (V_mod_d d _) rel2 dminus s5 ?_
      rw [ZMod.χ₄_nat_one_mod_four (by omega), ZMod.χ₄_nat_three_mod_four (by omega)]; rfl

lemma three_pow_mod (c : ℕ) (hc : 0 < c) : 3 ^ c % 24 = 3 ∨ 3 ^ c % 24 = 9 := by
  induction c with
  | zero => omega
  | succ c ih =>
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp
    · rw [pow_succ]; have := ih h; omega

theorem tr_not_square {d n : ℕ} (hd : d % 4 = 3) (hn1 : 1 < n) (hn2 : n % 2 = 1) (hn3 : n % 3 ≠ 0)
    (x : ℤ) : tr (d + 1) n ≠ x ^ 2 := by
  intro hx
  -- `n = ε + 3 ^ c * q` with `ε = ±1`, `c ≥ 1`, `3 ∤ q`
  obtain ⟨ε, N, hε, hN, hN0, hN3⟩ : ∃ (ε : ℤ) (N : ℕ), (ε = 1 ∨ ε = -1) ∧ (n : ℤ) = ε + N ∧ N ≠ 0 ∧ 3 ∣ N := by
    have : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h | h
    · exact ⟨1, n - 1, Or.inl rfl, by omega, by omega, by omega⟩
    · exact ⟨-1, n + 1, Or.inr rfl, by omega, by omega, by omega⟩
  obtain ⟨c, q, hq, hNq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 3 (by norm_num)
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp at hNq; omega
    · exact h
  have hk := three_pow_mod c hc
  obtain ⟨r, hr⟩ : ∃ r, 3 ^ c = 2 * r + 1 := ⟨3 ^ c / 2, by omega⟩
  have hr12 : r % 12 = 1 ∨ r % 12 = 4 := by omega
  obtain ⟨hp, hm⟩ := symbol hd hr12
  obtain ⟨ht, -⟩ := tr_odd d r
  have hpos : 0 < 2 * (d + 2) * V d r ^ 2 := by have := V_pos d r; positivity
  have hmod : ((2 * (d + 2) * V d r ^ 2 - 1 : ℕ) : ℤ) = 2 * tr (d + 1) (2 * r + 1) + 1 := by
    rw [Nat.cast_sub (by omega), ht]; push_cast; ring
  -- `T_n ≡ T_{k ± 1}`
  have hcase : ∀ i : ℤ, (∃ j : ℤ, (n : ℤ) = i + 3 * (2 * r + 1) * j) →
      jacobiSym (tr (d + 1) i) (2 * (d + 2) * V d r ^ 2 - 1) = -1 → False := by
    rintro i ⟨j, hj⟩ hJ
    have hper := period_mul (d + 1) (2 * r + 1) i j
    rw [← hj, ← hmod, hx] at hper
    have : jacobiSym (x ^ 2) (2 * (d + 2) * V d r ^ 2 - 1) = -1 := by
      rw [← hJ]
      apply jacobiSym.mod_left'
      exact (Int.modEq_iff_dvd.mpr hper).symm
    rw [pow_two, jacobiSym.mul_left] at this
    nlinarith [mul_self_nonneg (jacobiSym x (2 * (d + 2) * V d r ^ 2 - 1))]
  have hm1 : jacobiSym (tr (d + 1) (-(2 * r))) (2 * (d + 2) * V d r ^ 2 - 1) = -1 := by rw [tr_neg]; exact hm
  have hp1 : jacobiSym (tr (d + 1) (-(2 * r + 2))) (2 * (d + 2) * V d r ^ 2 - 1) = -1 := by rw [tr_neg]; exact hp
  have hN' : (N : ℤ) = (2 * r + 1) * q := by rw [hNq, hr]; push_cast; ring
  have hq3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hq3 with h | h <;> rcases hε with rfl | rfl
  · exact hcase (2 * r + 2) ⟨(q / 3 : ℕ), by rw [hN, hN']; have : (q : ℤ) = 3 * (q / 3 : ℕ) + 1 := by omega
                                             rw [this]; push_cast; ring⟩ hp
  · exact hcase (2 * r) ⟨(q / 3 : ℕ), by rw [hN, hN']; have : (q : ℤ) = 3 * (q / 3 : ℕ) + 1 := by omega
                                         rw [this]; push_cast; ring⟩ hm
  · exact hcase (-(2 * r)) ⟨(q / 3 + 1 : ℕ), by rw [hN, hN']; have : (q : ℤ) = 3 * (q / 3 : ℕ) + 2 := by omega
                                                rw [this]; push_cast; ring⟩ hm1
  · exact hcase (-(2 * r + 2)) ⟨(q / 3 + 1 : ℕ), by rw [hN, hN']; have : (q : ℤ) = 3 * (q / 3 : ℕ) + 2 := by omega
                                                    rw [this]; push_cast; ring⟩ hp1

/-- The step `H1`. -/
theorem step : ∀ p b x : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 7) → 0 < b → b % 2 = 0 →
    (T ℤ (p : ℤ)).eval ((b : ℤ) ^ 2) ≠ (x : ℤ) ^ 2 := by
  intro p b x hp hp8 hb hb2
  obtain ⟨e, rfl⟩ : ∃ e, b = 2 * e := ⟨b / 2, by omega⟩
  have he : 0 < e ^ 2 := by have : 0 < e := by omega
                            positivity
  have h := tr_not_square (d := 4 * e ^ 2 - 1) (n := p) (by omega) hp.one_lt (by omega)
    (fun h3 => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h3)
      omega) x
  have hd : (((4 * e ^ 2 - 1 : ℕ) : ℤ) + 1) = ((2 * e : ℕ) : ℤ) ^ 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hd] at h
  exact h


/-! ### Even squares are not Chebyshev values -/

/-- For even `a`: `T_{2k}(a)` is odd and `T_{2k+1}(a) = a * w` with `w` odd. -/
lemma tr_parity {a : ℤ} (ha : Even a) (k : ℕ) :
    Odd (tr a (2 * k)) ∧ ∃ w, Odd w ∧ tr a (2 * k + 1) = a * w := by
  induction k with
  | zero => exact ⟨by simp [tr_zero], 1, odd_one, by simp [tr_one]⟩
  | succ k ih =>
    obtain ⟨h0, w, hw, h1⟩ := ih
    have s1 := tr_step a (2 * k)
    have s2 := tr_step a (2 * k + 1)
    have e3 : (2 * ((k + 1 : ℕ) : ℤ)) = 2 * k + 2 := by push_cast; ring
    rw [e3]
    rw [show (2 * (k : ℤ) + 1 + 1) = 2 * k + 2 by ring,
      show (2 * (k : ℤ) + 1 + 2) = 2 * k + 2 + 1 by ring] at s2
    rw [show (2 * (k : ℤ) + 1) = 2 * k + 1 from rfl] at s1
    rw [show (2 * (k : ℤ) + 2) = 2 * k + 2 from rfl] at s1
    have s1' : tr a (2 * k + 2) = 2 * a * (a * w) - tr a (2 * k) := by
      rw [← h1, ← s1]
    have s1'' : tr a (2 * k + 2) = 2 * a * (a * w) - tr a (2 * k) := s1'
    obtain ⟨c, hc⟩ := ha
    obtain ⟨m, hm⟩ := h0
    obtain ⟨p, hp⟩ := hw
    have hodd : Odd (tr a (2 * k + 2)) := ⟨2 * c * (c + c) * w - m - 1, by
      rw [s1'', hm, hc, hp]; ring⟩
    refine ⟨hodd, 2 * tr a (2 * k + 2) - w, ?_, ?_⟩
    · obtain ⟨q, hq⟩ := hodd
      exact ⟨2 * q + 1 - p - 1 + 0, by rw [hq, hp]; ring⟩
    · rw [s2, h1]; ring


/-- Parity of `T_n(a)` for arbitrary `a`: even index odd, odd index congruent to `a`. -/
lemma tr_parity_gen (a : ℤ) (k : ℕ) :
    Odd (tr a (2 * k)) ∧ Even (tr a (2 * k + 1) - a) := by
  induction k with
  | zero => exact ⟨by simp [tr_zero], by simp [tr_one]⟩
  | succ k ih =>
    obtain ⟨⟨m, hm⟩, ⟨p, hp⟩⟩ := ih
    have s1 := tr_step a (2 * k)
    have s2 := tr_step a (2 * k + 1)
    have e3 : (2 * ((k + 1 : ℕ) : ℤ)) = 2 * k + 2 := by push_cast; ring
    rw [e3]
    rw [show (2 * (k : ℤ) + 1 + 1) = 2 * k + 2 by ring,
      show (2 * (k : ℤ) + 1 + 2) = 2 * k + 2 + 1 by ring] at s2
    have t2 : tr a (2 * k + 2) = 2 * a * tr a (2 * k + 1) - tr a (2 * k) := s1
    have hp' : tr a (2 * k + 1) = a + (p + p) := by linarith
    refine ⟨⟨a * (a + (p + p)) - m - 1, by rw [t2, hp', hm]; ring⟩,
      ⟨a * tr a (2 * k + 2) - a - p, by rw [s2, hp']; ring⟩⟩

/-- `T_{k+1}(a) ≥ a`, and `T_k` is nondecreasing, for `a ≥ 1`. -/
lemma tr_mono {a : ℤ} (ha : 1 ≤ a) (k : ℕ) :
    1 ≤ tr a k ∧ tr a k ≤ tr a (k + 1) ∧ a ≤ tr a (k + 1) := by
  induction k with
  | zero => simp [tr_zero, tr_one, ha]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have s := tr_step a k
    push_cast
    rw [show ((k : ℤ) + 1 + 1) = k + 2 by ring, s]
    refine ⟨by linarith, ?_, ?_⟩ <;>
      nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 (h1.trans h2))]


/-- `T_3(b) = b (4 b ^ 2 - 3)` is never a square for `b > 1`. -/
lemma cubic_not_square {b : ℤ} (hb : 1 < b) (x : ℤ) : b * (4 * b ^ 2 - 3) ≠ x ^ 2 := by
  intro h
  by_cases h3 : (3 : ℤ) ∣ b
  · obtain ⟨e, rfl⟩ := h3
    have he : 0 < e := by omega
    have h3x : (3 : ℤ) ∣ x := by
      apply Int.prime_three.dvd_of_dvd_pow (n := 2)
      exact ⟨e * (12 * e ^ 2 - 1) * 3, by rw [← h]; ring⟩
    obtain ⟨y, rfl⟩ := h3x
    have h' : (12 * e ^ 2 - 1) * e = y ^ 2 := by linarith
    have hc : IsCoprime (12 * e ^ 2 - 1) e := ⟨-1, 12 * e, by ring⟩
    obtain ⟨a0, ha0 | ha0⟩ := Int.sq_of_isCoprime hc h'
    · have := congrArg (Int.cast : ℤ → ZMod 4) ha0
      push_cast at this
      generalize (a0 : ZMod 4) = z at this
      generalize (e : ZMod 4) = f at this
      revert z f
      decide
    · nlinarith [sq_nonneg a0]
  · have hc : IsCoprime (4 * b ^ 2 - 3) b := by
      have h1 : IsCoprime b 3 := (Int.prime_three.irreducible.coprime_iff_not_dvd.mpr h3).symm
      have h2 := (h1.neg_right).add_mul_left_right (4 * b)
      rw [show 4 * b ^ 2 - 3 = -3 + b * (4 * b) by ring]
      exact h2.symm
    have h' : (4 * b ^ 2 - 3) * b = x ^ 2 := by linarith
    obtain ⟨a0, ha0 | ha0⟩ := Int.sq_of_isCoprime hc h'
    · have hlt : |a0| < 2 * b := abs_lt_of_sq_lt_sq (by nlinarith) (by omega)
      have := pow_le_pow_left₀ (abs_nonneg a0) (show |a0| ≤ 2 * b - 1 by omega) 2
      rw [sq_abs] at this
      nlinarith
    · nlinarith [sq_nonneg a0]


lemma tr_three (b : ℤ) : tr b 3 = b * (4 * b ^ 2 - 3) := by
  have s0 := tr_step b 0
  have s1 := tr_step b 1
  norm_num [tr_zero, tr_one] at s0 s1
  rw [s1, s0]
  ring

lemma tr_mul_three (a j : ℤ) : tr a (3 * j) = tr (tr a j) 3 := by
  simp only [tr, T_mul, eval_comp]

/-- `T_n(a)` is never an even square for `a > 1`, `n > 1`. -/
theorem tr_even_square {a : ℤ} (ha : 1 < a) {n : ℕ} (hn : 1 < n) {x : ℤ} (hx : Even x) :
    tr a n ≠ x ^ 2 := by
  intro h
  obtain ⟨c, rfl⟩ := hx
  have hsq : (c + c) ^ 2 = 2 * (2 * c ^ 2) := by ring
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
  · -- even index: `T_n(a)` is odd
    subst hk
    obtain ⟨m, hm⟩ := (tr_parity_gen a k).1
    push_cast at h
    have e : 2 * m + 1 = 2 * (2 * c ^ 2) := by rw [← hm, h, hsq]
    omega
  · subst hk
    push_cast at h
    -- `a` is a multiple of 4
    have h4 : 4 ∣ a := by
      by_cases hae : Even a
      · obtain ⟨-, w, ⟨p, hp⟩, h1⟩ := tr_parity hae k
        obtain ⟨r, hr⟩ := hae
        rw [h1, hsq] at h
        exact ⟨c ^ 2 - r * p, by rw [hp] at h; nlinarith⟩
      · exfalso
        obtain ⟨-, p, hp⟩ := tr_parity_gen a k
        obtain ⟨q, hq⟩ := Int.not_even_iff_odd.mp hae
        have e : a + (p + p) = 2 * (2 * c ^ 2) := by rw [← hsq, ← h]; linarith
        omega
    obtain ⟨d, hd⟩ : ∃ d : ℕ, a = d + 1 := ⟨(a - 1).toNat, by omega⟩
    have hd4 : d % 4 = 3 := by omega
    by_cases h3 : (2 * k + 1) % 3 = 0
    · obtain ⟨j, hj⟩ : ∃ j, 2 * k + 1 = 3 * (j + 1) := ⟨(2 * k + 1) / 3 - 1, by omega⟩
      have hb : a ≤ tr a (j + 1) := (tr_mono ha.le j).2.2
      have h' : tr a (3 * ((j : ℤ) + 1)) = (c + c) ^ 2 := by
        rw [← h]; congr 1; exact_mod_cast hj.symm
      rw [tr_mul_three, tr_three] at h'
      exact cubic_not_square (by linarith) _ h'
    · rw [hd] at h
      exact tr_not_square hd4 hn (by omega) (by omega) (c + c) (by exact_mod_cast h)

end SqCheb

theorem solution (a : ℤ) (ha : 1 < a) (n : ℕ) (hn : 1 < n) (x : ℤ) (hx : Even x) :
    (Polynomial.Chebyshev.T ℤ (n : ℤ)).eval a ≠ x ^ 2 :=
  SqCheb.tr_even_square ha hn hx
