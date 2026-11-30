-- Prove2me | solution 1 for IOM.gcmPoly_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T15:19:57.824667+00:00
-- url     : https://prove2.me/submissions/91d8dc05-b022-4bb5-b3f3-ee9b07bec0cf

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Mathlib.FieldTheory.Finite.Extension

set_option maxRecDepth 100000

namespace GF2N

open Polynomial

noncomputable def P : ℕ → (ZMod 2)[X]
  | 0 => 0
  | n + 1 => (if (n + 1) % 2 = 1 then 1 else 0) + X * P ((n + 1) / 2)
decreasing_by omega

theorem P_zero : P 0 = 0 := by rw [P]

theorem P_eq (n : ℕ) : P n = (if n % 2 = 1 then 1 else 0) + X * P (n / 2) := by
  cases n with
  | zero => simp [P_zero]
  | succ n => rw [P]

theorem xor_mod_two (a b : ℕ) : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
  have h := Nat.testBit_xor a b 0
  simp only [Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with hc | hc <;>
  simp [ha, hb, hc] at h ⊢

theorem P_xor : ∀ (a b : ℕ), P (a ^^^ b) = P a + P b := by
  intro a b
  obtain ⟨s, h⟩ : ∃ s, a + b = s := ⟨_, rfl⟩
  induction s using Nat.strong_induction_on generalizing a b with | _ s ih =>
  by_cases h0 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h0
    simp [P_zero]
  · have hlt : a / 2 + b / 2 < s := by omega
    rw [P_eq (a ^^^ b), P_eq a, P_eq b, Nat.xor_div_two,
      ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl, xor_mod_two]
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      simpa using CharP.cast_eq_zero (ZMod 2)[X] 2
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [ha, hb] <;> first | ring1 | linear_combination (-1 : (ZMod 2)[X]) * h2

theorem P_two_mul (n : ℕ) : P (2 * n) = X * P n := by
  rw [P_eq (2 * n)]
  simp

theorem P_shiftLeft (a k : ℕ) : P (a <<< k) = P a * X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.shiftLeft_succ, P_two_mul, ih]; ring

theorem P_one : P 1 = 1 := by
  rw [P_eq]; simp [P_zero]


/-- Carry-less multiplication with fuel. -/
def cmulF : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, a, b => (if b % 2 = 1 then a else 0) ^^^ (cmulF n a (b / 2) <<< 1)

theorem P_cmulF : ∀ (n a b : ℕ), b < 2 ^ n → P (cmulF n a b) = P a * P b := by
  intro n
  induction n with
  | zero =>
    intro a b hb
    have : b = 0 := by simpa using hb
    subst this
    simp [cmulF, P_zero]
  | succ n ih =>
    intro a b hb
    have hb2 : b / 2 < 2 ^ n := by rw [pow_succ] at hb; omega
    rw [cmulF, P_xor, P_shiftLeft, ih a (b / 2) hb2, P_eq b]
    by_cases h : b % 2 = 1 <;> simp [h, P_zero] <;> ring

/-- Reduction modulo the polynomial `fN` of degree `128`, with fuel. -/
def redF (fN : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | i + 1, n => redF fN i (if n.testBit (128 + i) then n ^^^ (fN <<< i) else n)

theorem step_cong (fN i n : ℕ) :
    P fN ∣ P n - P (if n.testBit (128 + i) then n ^^^ (fN <<< i) else n) := by
  split_ifs
  · rw [P_xor, P_shiftLeft]
    exact ⟨-X ^ i, by ring⟩
  · simp

theorem redF_cong (fN : ℕ) : ∀ (i n : ℕ), P fN ∣ P n - P (redF fN i n) := by
  intro i
  induction i with
  | zero => intro n; simp [redF]
  | succ i ih =>
    intro n
    rw [redF]
    have := dvd_add (step_cong fN i n) (ih (if n.testBit (128 + i) then n ^^^ (fN <<< i) else n))
    rwa [sub_add_sub_cancel] at this


theorem two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  simpa using CharP.cast_eq_zero (ZMod 2)[X] 2

/-- GCM's polynomial `1 + x + x^2 + x^7 + x^128` as a number. -/
def fN : ℕ := 2 ^ 128 + 135

theorem P_fN : P fN = 1 + X + X ^ 2 + X ^ 7 + X ^ 128 := by
  have h : fN = 1 ^^^ (1 <<< 1) ^^^ (1 <<< 2) ^^^ (1 <<< 7) ^^^ (1 <<< 128) := by
    unfold fN; decide +kernel
  rw [h, P_xor, P_xor, P_xor, P_xor, P_shiftLeft, P_shiftLeft, P_shiftLeft, P_shiftLeft, P_one]
  ring

/-- One squaring modulo `fN`. -/
def sqr (a : ℕ) : ℕ := redF fN 128 (cmulF 128 a a)

def stepS (s : ℕ × Bool) : ℕ × Bool :=
  match s with
  | (v, ok) => (sqr v, ok && decide (v < 2 ^ 128))

/-- `chain k` is `x^(2^k) mod fN`, with a flag recording that every intermediate value
fitted in 128 bits. -/
def chain : ℕ → ℕ × Bool
  | 0 => (2, true)
  | k + 1 => stepS (chain k)

theorem P_two : P 2 = X := by
  have := P_two_mul 1
  rw [P_one] at this; simpa using this

theorem chain_cong : ∀ k, (chain k).2 = true → P fN ∣ P (chain k).1 - X ^ 2 ^ k := by
  intro k
  induction k with
  | zero => intro _; simp [chain, P_two]
  | succ k ih =>
    intro h
    rcases hc : chain k with ⟨v, ok⟩
    have h' : (chain (k + 1)).2 = true := h
    simp only [chain, hc, stepS, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨hok, hv⟩ := h'
    have ih' := ih (by simp [hc, hok])
    rw [hc] at ih'
    simp only [chain, hc, stepS]
    have h1 := redF_cong fN 128 (cmulF 128 v v)
    rw [P_cmulF 128 v v (by simpa using hv), sqr] at *
    have h2 : P fN ∣ P v * P v - (X ^ 2 ^ k) * (X ^ 2 ^ k) := by
      have : P v * P v - (X ^ 2 ^ k) * (X ^ 2 ^ k) = (P v - X ^ 2 ^ k) * (P v + X ^ 2 ^ k) := by ring
      rw [this]; exact dvd_mul_of_dvd_left ih' _
    have h3 := dvd_sub h2 h1
    have e : (X : (ZMod 2)[X]) ^ 2 ^ (k + 1) = (X ^ 2 ^ k) * (X ^ 2 ^ k) := by rw [pow_succ, pow_mul, sq]
    rw [e]
    have e2 : P v * P v - X ^ 2 ^ k * X ^ 2 ^ k - (P v * P v - P (redF fN 128 (cmulF 128 v v))) =
        P (redF fN 128 (cmulF 128 v v)) - X ^ 2 ^ k * X ^ 2 ^ k := by ring
    rwa [e2] at h3

theorem chain128 : chain 128 = (2, true) := by decide +kernel


theorem chain_cong_fst (k v : ℕ) (hc : chain k = (v, true)) : P fN ∣ P v - X ^ 2 ^ k := by
  have := chain_cong k (by rw [hc])
  rwa [hc] at this

theorem dvd_big : P fN ∣ P 2 - X ^ 2 ^ 128 := chain_cong_fst 128 2 chain128

structure St where
  r0 : ℕ
  u0 : ℕ
  v0 : ℕ
  r1 : ℕ
  u1 : ℕ
  v1 : ℕ

def eStep (s : St) : St :=
  if s.r1 = 0 then s
  else if s.r0 ≠ 0 ∧ Nat.log2 s.r1 ≤ Nat.log2 s.r0 then
    { s with
      r0 := s.r0 ^^^ (s.r1 <<< (Nat.log2 s.r0 - Nat.log2 s.r1))
      u0 := s.u0 ^^^ (s.u1 <<< (Nat.log2 s.r0 - Nat.log2 s.r1))
      v0 := s.v0 ^^^ (s.v1 <<< (Nat.log2 s.r0 - Nat.log2 s.r1)) }
  else ⟨s.r1, s.u1, s.v1, s.r0, s.u0, s.v0⟩

def eucF : ℕ → St → St
  | 0, s => s
  | n + 1, s => eucF n (eStep s)

/-- The Bezout invariant for `F = P fN` and `H = P hN`. -/
def Inv (hN : ℕ) (s : St) : Prop :=
  P s.r0 = P s.u0 * P fN + P s.v0 * P hN ∧ P s.r1 = P s.u1 * P fN + P s.v1 * P hN

theorem eStep_inv (hN : ℕ) (s : St) (h : Inv hN s) : Inv hN (eStep s) := by
  obtain ⟨h0, h1⟩ := h
  unfold eStep
  split_ifs with ha hb
  · exact ⟨h0, h1⟩
  · simp only [Inv, P_xor, P_shiftLeft]
    refine ⟨?_, h1⟩
    rw [h0, h1]; ring
  · exact ⟨h1, h0⟩

theorem eucF_inv (hN : ℕ) : ∀ (n : ℕ) (s : St), Inv hN s → Inv hN (eucF n s) := by
  intro n
  induction n with
  | zero => intro s h; exact h
  | succ n ih => intro s h; exact ih _ (eStep_inv hN s h)

/-- `H = x^(2^64) + x mod fN`. -/
def hN : ℕ := (chain 64).1 ^^^ 2

def eucFinal : St := eucF 700 ⟨fN, 1, 0, hN, 0, 1⟩

theorem euc_ok : (eucFinal.r0 = 1 ∨ eucFinal.r1 = 1) := by
  unfold eucFinal hN
  decide +kernel

theorem coprime_hN : IsCoprime (P fN) (P hN) := by
  have hinv := eucF_inv hN 700 ⟨fN, 1, 0, hN, 0, 1⟩ (by
    simp [Inv, P_one, P_zero])
  change Inv hN eucFinal at hinv
  rcases euc_ok with h | h
  · refine ⟨P eucFinal.u0, P eucFinal.v0, ?_⟩
    have := hinv.1
    rw [h, P_one] at this
    linear_combination -this
  · refine ⟨P eucFinal.u1, P eucFinal.v1, ?_⟩
    have := hinv.2
    rw [h, P_one] at this
    linear_combination -this


theorem chain64_ok : (chain 64).2 = true := by decide +kernel

theorem coprime_aux (F v Y c : (ZMod 2)[X]) (hc : v - Y = F * c)
    (cop : IsCoprime F (v + X)) : IsCoprime F (Y - X) := by
  have e : Y - X = (v + X) + F * (-c) := by
    linear_combination (-1 : (ZMod 2)[X]) * hc + (-X) * two_eq_zero
  rw [e]
  exact cop.add_mul_left_right (-c)

theorem coprime_64 : IsCoprime (P fN) (X ^ 2 ^ 64 - X) := by
  have hp : ∀ p : ℕ × Bool, p.2 = true → p = (p.1, true) := by
    rintro ⟨v, ok⟩ h
    simp at h
    simp [h]
  have h1 := chain_cong_fst 64 (chain 64).1 (hp _ chain64_ok)
  obtain ⟨c, hc⟩ := h1
  have cop : IsCoprime (P fN) (P (chain 64).1 + X) := by
    have := coprime_hN
    rwa [hN, P_xor, P_two] at this
  exact coprime_aux _ _ _ c hc cop

theorem dvd_flip (F v Y : (ZMod 2)[X]) (hv : v = X) (h : F ∣ v - Y) : F ∣ Y - X := by
  subst hv; exact dvd_sub_comm.1 h

theorem dvd_128 : P fN ∣ X ^ 2 ^ 128 - X := dvd_flip _ _ _ P_two dvd_big

theorem natDegree_P_fN : (P fN).natDegree = 128 := by
  rw [P_fN]; compute_degree!

theorem P_fN_ne : P fN ≠ 0 := by
  intro h; have := natDegree_P_fN; rw [h] at this; simp at this

theorem irreducible_P_fN : Irreducible (P fN) := by
  have hnu : ¬ IsUnit (P fN) := by
    intro h; have := Polynomial.natDegree_eq_zero_of_isUnit h
    rw [natDegree_P_fN] at this; omega
  obtain ⟨g, hg, hgd⟩ := WfDvdMonoid.exists_irreducible_factor hnu P_fN_ne
  have hcard : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have key : ∀ n : ℕ, g.natDegree ∣ n ↔ g ∣ (X : (ZMod 2)[X]) ^ 2 ^ n - X := by
    intro n
    have := hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)
    rwa [hcard] at this
  have hdeg : g.natDegree ∣ 128 := (key 128).2 (hgd.trans dvd_128)
  have hgne : g ≠ 0 := hg.ne_zero
  by_cases h : g.natDegree = 128
  · obtain ⟨c, hc⟩ := hgd
    have hcne : c ≠ 0 := by rintro rfl; simp at hc; exact P_fN_ne hc
    have hd := natDegree_P_fN
    rw [hc, Polynomial.natDegree_mul hgne hcne, h] at hd
    have hc0 : c.natDegree = 0 := by omega
    have hu : IsUnit c := by
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hcne, hc0]; rfl
    rw [hc]
    exact (irreducible_mul_isUnit hu).2 hg
  · exfalso
    have h64 : g.natDegree ∣ 64 := by
      have : g.natDegree ∣ 2 ^ 7 := by simpa using hdeg
      obtain ⟨j, hj, hj2⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 this
      rw [hj2]
      have : j ≠ 7 := by rintro rfl; apply h; simpa using hj2
      exact (pow_dvd_pow 2 (by omega : j ≤ 6)).trans (by norm_num)
    exact hg.not_isUnit (coprime_64.isUnit_of_dvd' hgd ((key 64).1 h64))

end GF2N

theorem solution : Irreducible IOM.gcmPoly := by
  have h : IOM.gcmPoly = GF2N.P GF2N.fN := by rw [GF2N.P_fN]; rfl
  rw [h]
  exact GF2N.irreducible_P_fN
