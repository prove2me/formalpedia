-- Prove2me | solution 1 for SimpleOmega94.halving_mixing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T15:02:13.34578+00:00
-- url     : https://prove2.me/submissions/286c0b49-374e-4f1e-9db6-ee214f0e3963

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.HalvingMixing

/-! # Section 1: Bit-vectors, computable `𝔽₂[x]/(P)` arithmetic, and explicit mixing families

We use a single uniform little-endian integer encoding for bit vectors `x : Fin n → Bool`
(`bitsToNat x < 2 ^ n`, inverse `natToBits n m`). Under this encoding:
- XOR on `Fin n → Bool` corresponds to `Nat.xor`.
- High-`k` projection (depth-`k` dyadic prefix of an `n`-bit string) is `m >>> (n - k)`.
- Low-`d` bits are `m % 2 ^ d`.
This single convention is shared identically by both the mathematical proofs (Parts 1 & 2)
and the verified word-RAM program `progH3` (Part 2 (H3)). -/

/-! ## 1.1 Bit-vector conversions and XOR -/

private def xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (y i)

private def natToBits (n m : ℕ) : Fin n → Bool :=
  fun i => Nat.testBit m i.1

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma testBit_eq_mod_two (m i : ℕ) :
    Nat.testBit m i = decide ((m / 2 ^ i) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hmod : (m / 2 ^ i) % 2 = 0 ∨ (m / 2 ^ i) % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h]

private lemma natToBits_bitsToNat {n : ℕ} (x : Fin n → Bool) :
    natToBits n (bitsToNat x) = x := by
  funext i
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    unfold natToBits bitsToNat
    rw [Fin.sum_univ_castSucc]
    set low := ∑ j : Fin n, if x j.castSucc then 2 ^ (j.castSucc : Fin (n + 1)).1 else 0
    have hlow_eq : low = bitsToNat (fun j : Fin n => x j.castSucc) := rfl
    have hlow_lt : low < 2 ^ n := hlow_eq ▸ bitsToNat_lt _
    simp only [Fin.val_last]
    by_cases hi : i.1 < n
    · have hi' : i = (⟨i.1, hi⟩ : Fin n).castSucc := by ext; rfl
      rw [hi']
      simp only [Fin.val_castSucc, testBit_eq_mod_two]
      have hdiv : (low + (if x (Fin.last n) then 2 ^ n else 0)) / 2 ^ i.1 =
          low / 2 ^ i.1 + (if x (Fin.last n) then 2 ^ (n - i.1) else 0) := by
        cases x (Fin.last n)
        · simp
        · simp only [ite_true]
          have hpow : 2 ^ n = 2 ^ i.1 * 2 ^ (n - i.1) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
          rw [hpow, Nat.add_mul_div_left _ _ (by positivity)]
      rw [hdiv]
      have hmod2 : (low / 2 ^ i.1 + (if x (Fin.last n) then 2 ^ (n - i.1) else 0)) % 2 =
          (low / 2 ^ i.1) % 2 := by
        cases x (Fin.last n)
        · simp
        · simp only [ite_true]
          have hpow : 2 ^ (n - i.1) = 2 * 2 ^ (n - i.1 - 1) := by
            have hsub : n - i.1 = (n - i.1 - 1) + 1 := by omega
            conv_lhs => rw [hsub, pow_succ']
          rw [hpow]
          omega
      rw [hmod2, ← testBit_eq_mod_two]
      have hprev := ih (fun j => x j.castSucc) ⟨i.1, hi⟩
      simpa [natToBits, hlow_eq] using hprev
    · have hilast : i = Fin.last n := by ext; simp; omega
      subst hilast
      simp only [Fin.val_last, testBit_eq_mod_two]
      cases hlast : x (Fin.last n)
      · simp only [Bool.false_eq_true, ite_false, add_zero]
        rw [Nat.div_eq_of_lt hlow_lt]
        rfl
      · simp only [ite_true]
        rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlow_lt]
        rfl

private lemma bitsToNat_natToBits {n m : ℕ} (hm : m < 2 ^ n) :
    bitsToNat (natToBits n m) = m := by
  induction n generalizing m with
  | zero => simp [bitsToNat]; omega
  | succ n ih =>
    unfold bitsToNat natToBits
    rw [Fin.sum_univ_castSucc]
    set m0 := m % 2 ^ n
    set m1 := m / 2 ^ n
    have hm_split : m0 + m1 * 2 ^ n = m := Nat.mod_add_div' m (2 ^ n)
    have hm1_le : m1 ≤ 1 := by
      have : m < 2 ^ n * 2 := by rw [pow_succ] at hm; exact hm
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
    have hlow : ∀ j : Fin n, Nat.testBit m j.1 = Nat.testBit m0 j.1 := by
      intro j
      rw [Nat.testBit_mod_two_pow]
      simp [j.2]
    have hsum_low :
        (∑ j : Fin n, if Nat.testBit m (j.castSucc : Fin (n + 1)).1 then
          2 ^ (j.castSucc : Fin (n + 1)).1 else 0) = m0 := by
      have := ih (Nat.mod_lt m (by positivity : 0 < 2 ^ n))
      simpa [bitsToNat, natToBits, hlow] using this
    rw [hsum_low]
    simp only [Fin.val_last, testBit_eq_mod_two]
    have hm1_cases : m1 = 0 ∨ m1 = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp hm1_le
    rcases hm1_cases with h0 | h1
    · have hdiv : m / 2 ^ n = 0 := h0
      rw [hdiv]
      simp only [Nat.zero_mod, zero_ne_one, decide_false, Bool.false_eq_true, ite_false, add_zero]
      rw [h0, zero_mul, add_zero] at hm_split
      exact hm_split
    · have hdiv : m / 2 ^ n = 1 := h1
      rw [hdiv]
      simp only [Nat.one_mod, decide_true, ite_true]
      rw [h1, one_mul] at hm_split
      exact hm_split

private lemma bitsToNat_injective {n : ℕ} : Function.Injective (@bitsToNat n) := by
  intro x y h
  rw [← natToBits_bitsToNat x, ← natToBits_bitsToNat y, h]

private lemma bitsToNat_xorVec {n : ℕ} (x y : Fin n → Bool) :
    bitsToNat (xorVec x y) = bitsToNat x ^^^ bitsToNat y := by
  have hlt : bitsToNat x ^^^ bitsToNat y < 2 ^ n :=
    Nat.xor_lt_two_pow (bitsToNat_lt x) (bitsToNat_lt y)
  rw [← bitsToNat_natToBits hlt]
  congr 1
  funext i
  have hx := congrFun (natToBits_bitsToNat x) i
  have hy := congrFun (natToBits_bitsToNat y) i
  simp only [natToBits, xorVec, Nat.testBit_xor] at hx hy ⊢
  rw [hx, hy]

private lemma xorVec_assoc {n : ℕ} (x y z : Fin n → Bool) :
    xorVec (xorVec x y) z = xorVec x (xorVec y z) := by
  funext i; simp [xorVec]

private lemma xorVec_comm {n : ℕ} (x y : Fin n → Bool) :
    xorVec x y = xorVec y x := by
  funext i; simp [xorVec, Bool.xor_comm]

private lemma xorVec_self {n : ℕ} (x : Fin n → Bool) :
    xorVec x x = fun _ => false := by
  funext i; simp [xorVec]

private lemma xorVec_cancel_right {n : ℕ} (x y : Fin n → Bool) :
    xorVec (xorVec x y) y = x := by
  funext i; simp [xorVec]

private lemma xorVec_false_right {n : ℕ} (x : Fin n → Bool) :
    xorVec x (fun _ => false) = x := by
  funext i; simp [xorVec]

/-! ## 1.2 Computable `𝔽₂[x]` arithmetic on `ℕ` bitmasks -/

/-- Convert a natural number bitmask `m` to the polynomial `∑ i, (bit i of m) * X^i` over `ZMod 2`. -/
private def natToPoly (m : ℕ) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range (Nat.log 2 m + 1),
    if Nat.testBit m i then Polynomial.X ^ i else 0

private lemma coeff_natToPoly (m i : ℕ) :
    (natToPoly m).coeff i = if Nat.testBit m i then (1 : ZMod 2) else 0 := by
  unfold natToPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hi : i < Nat.log 2 m + 1
  · rw [Finset.sum_eq_single i]
    · split_ifs <;> simp [Polynomial.coeff_X_pow]
    · intro j _ hj
      split_ifs
      · simp [Polynomial.coeff_X_pow, Ne.symm hj]
      · simp
    · intro hmem; exact absurd (Finset.mem_range.mpr hi) hmem
  · have hfalse : Nat.testBit m i = false := by
      by_cases hm : m = 0
      · subst hm; simp
      · apply Nat.testBit_eq_false_of_lt
        have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
        exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [hfalse, if_neg Bool.false_ne_true]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : i ≠ j := by
      have := Finset.mem_range.mp hj
      omega
    split_ifs
    · simp [Polynomial.coeff_X_pow, hne]
    · simp

private lemma natToPoly_zero : natToPoly 0 = 0 := by
  ext i; simp [coeff_natToPoly]

private lemma natToPoly_one : natToPoly 1 = 1 := by
  ext i
  rw [coeff_natToPoly, Polynomial.coeff_one]
  cases i with
  | zero => simp
  | succ i =>
    have : Nat.testBit 1 (i + 1) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [this]

private lemma natToPoly_injective : Function.Injective natToPoly := by
  intro a b h
  apply Nat.eq_of_testBit_eq
  intro i
  have hc := congrArg (fun p => p.coeff i) h
  simp only [coeff_natToPoly] at hc
  cases ha : Nat.testBit a i <;> cases hb : Nat.testBit b i <;> simp [ha, hb] at hc ⊢

private lemma natToPoly_xor (a b : ℕ) :
    natToPoly (a ^^^ b) = natToPoly a + natToPoly b := by
  ext i
  simp only [Polynomial.coeff_add, coeff_natToPoly, Nat.testBit_xor]
  cases Nat.testBit a i <;> cases Nat.testBit b i <;> decide

private lemma natToPoly_shiftLeft (a k : ℕ) :
    natToPoly (a <<< k) = natToPoly a * Polynomial.X ^ k := by
  ext i
  rw [coeff_natToPoly, Polynomial.coeff_mul_X_pow', coeff_natToPoly, Nat.testBit_shiftLeft]
  by_cases h : k ≤ i
  · simp [h]
  · simp [h]

private lemma natToPoly_ne_zero {m : ℕ} (hm : m ≠ 0) : natToPoly m ≠ 0 := by
  intro h
  exact hm (natToPoly_injective (h.trans natToPoly_zero.symm))

private lemma testBit_log_self {m : ℕ} (hm : m ≠ 0) :
    Nat.testBit m (Nat.log 2 m) = true := by
  rw [testBit_eq_mod_two]
  have hge : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm
  have hlt : m < 2 ^ Nat.log 2 m * 2 := by
    simpa [pow_succ] using Nat.lt_pow_succ_log_self (by omega) m
  have h1 : 1 ≤ m / 2 ^ Nat.log 2 m := Nat.div_pos hge (by positivity)
  have h2 : m / 2 ^ Nat.log 2 m < 2 := Nat.div_lt_of_lt_mul (by linarith)
  have hdiv : m / 2 ^ Nat.log 2 m = 1 := by omega
  rw [hdiv]; rfl

private lemma natDegree_natToPoly {m : ℕ} (hm : m ≠ 0) :
    (natToPoly m).natDegree = Nat.log 2 m := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_natToPoly]
    have hlt : m < 2 ^ i :=
      lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega) m)
        (Nat.pow_le_pow_right (by omega) (by omega))
    simp [Nat.testBit_eq_false_of_lt hlt]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_natToPoly, testBit_log_self hm]
    simp

private lemma natToPoly_monic {m : ℕ} (hm : m ≠ 0) : (natToPoly m).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_natToPoly hm, coeff_natToPoly,
    testBit_log_self hm]
  simp

private lemma natToPoly_lt_two_pow {m d : ℕ} (hm : m < 2 ^ d) :
    natToPoly m = 0 ∨ (natToPoly m).natDegree < d := by
  by_cases h0 : m = 0
  · left; rw [h0, natToPoly_zero]
  · right
    rw [natDegree_natToPoly h0]
    exact (Nat.log_lt_iff_lt_pow (by omega) h0).mpr hm

private lemma polyToNat_exists (p : Polynomial (ZMod 2)) :
    ∃ m : ℕ, natToPoly m = p ∧ (p ≠ 0 → m < 2 ^ (p.natDegree + 1)) := by
  let d := p.natDegree + 1
  let m := ∑ i ∈ Finset.range d, if p.coeff i = 1 then 2 ^ i else 0
  have heq : bitsToNat (fun i : Fin d => decide (p.coeff i.1 = 1)) = m := by
    unfold bitsToNat
    rw [Fin.sum_univ_eq_sum_range (fun i => if decide (p.coeff i = 1) then 2 ^ i else 0) d]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hm_lt : m < 2 ^ d := heq ▸ bitsToNat_lt _
  have hbit : ∀ i : ℕ, Nat.testBit m i = decide (p.coeff i = 1) := by
    intro i
    by_cases hi : i < d
    · have h1 := congrFun (natToBits_bitsToNat (fun j : Fin d => decide (p.coeff j.1 = 1))) ⟨i, hi⟩
      rw [heq] at h1
      exact h1
    · have htb : Nat.testBit m i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      have hc0 : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [htb, hc0]
  refine ⟨m, ?_, fun _ => hm_lt⟩
  ext i
  rw [coeff_natToPoly, hbit i]
  rcases zmod2_eq_zero_or_one (p.coeff i) with h | h <;> simp [h]

/-- Carry-less polynomial multiplication in `𝔽₂[x]` over `ℕ` bitmasks. -/
private def polyMulLoop (a b : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc =>
    let acc' := if Nat.testBit a n then acc ^^^ (b <<< n) else acc
    polyMulLoop a b n acc'

private def polyMulBits (a b : ℕ) : ℕ :=
  polyMulLoop a b (Nat.log 2 a + 1) 0

private lemma natToPoly_polyMulLoop (a b n acc : ℕ) :
    natToPoly (polyMulLoop a b n acc) =
      natToPoly acc +
        ∑ i ∈ Finset.range n, if Nat.testBit a i then natToPoly b * Polynomial.X ^ i else 0 := by
  induction n generalizing acc with
  | zero => simp [polyMulLoop]
  | succ n ih =>
    unfold polyMulLoop
    dsimp only
    rw [ih, Finset.sum_range_succ]
    split_ifs
    · rw [natToPoly_xor, natToPoly_shiftLeft]; ring
    · ring

private lemma natToPoly_polyMulBits (a b : ℕ) :
    natToPoly (polyMulBits a b) = natToPoly a * natToPoly b := by
  unfold polyMulBits
  rw [natToPoly_polyMulLoop, natToPoly_zero, zero_add]
  have ha : natToPoly a = ∑ i ∈ Finset.range (Nat.log 2 a + 1),
      if Nat.testBit a i then Polynomial.X ^ i else 0 := rfl
  rw [ha, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · ring
  · simp

/-- Carry-less polynomial remainder in `𝔽₂[x]` on `ℕ` bitmasks. -/
private def polyRemLoop (b : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | step + 1, a =>
    let db := Nat.log 2 b
    let a' := if Nat.testBit a (db + step) then a ^^^ (b <<< step) else a
    polyRemLoop b step a'

private def polyRemBits (a b : ℕ) : ℕ :=
  if b = 0 then a
  else polyRemLoop b (Nat.log 2 a + 1 - Nat.log 2 b) a

private lemma poly_add_mul_mod_self_left (p q r : Polynomial (ZMod 2)) :
    (p + q * r) % q = p % q := by
  rw [Polynomial.add_mod, EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right q r), add_zero]

private lemma natToPoly_polyRemLoop_modEq (b step a : ℕ) :
    natToPoly (polyRemLoop b step a) % natToPoly b = natToPoly a % natToPoly b := by
  induction step generalizing a with
  | zero => rfl
  | succ step ih =>
    unfold polyRemLoop
    dsimp only
    rw [ih]
    split_ifs
    · rw [natToPoly_xor, natToPoly_shiftLeft, poly_add_mul_mod_self_left]
    · rfl

private lemma polyRemLoop_lt (b step a : ℕ) (hb : b ≠ 0)
    (ha : a < 2 ^ (Nat.log 2 b + step)) :
    polyRemLoop b step a < 2 ^ Nat.log 2 b := by
  induction step generalizing a with
  | zero => simpa [polyRemLoop] using ha
  | succ step ih =>
    unfold polyRemLoop
    dsimp only
    apply ih
    set d := Nat.log 2 b + step
    have hlt_b : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by omega) b
    have htb_b : Nat.testBit b (Nat.log 2 b) = true := testBit_log_self hb
    have hbs_lt : b <<< step < 2 ^ (d + 1) := by
      rw [Nat.shiftLeft_eq]
      have hpow : 2 ^ (d + 1) = 2 ^ (Nat.log 2 b + 1) * 2 ^ step := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      exact Nat.mul_lt_mul_of_pos_right hlt_b (by positivity)
    have hbound : ∀ x : ℕ, x < 2 ^ (d + 1) → Nat.testBit x d = false → x < 2 ^ d := by
      intro x hx htd
      by_contra hge
      push Not at hge
      have h1 : 1 ≤ x / 2 ^ d := Nat.div_pos hge (by positivity)
      have h2 : x / 2 ^ d < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at hx; linarith)
      have hdiv : x / 2 ^ d = 1 := by omega
      rw [testBit_eq_mod_two, hdiv] at htd
      exact absurd htd (by decide)
    split_ifs with ht
    · apply hbound _ (Nat.xor_lt_two_pow (by simpa [d, Nat.add_assoc] using ha) hbs_lt)
      rw [Nat.testBit_xor, ht, Nat.testBit_shiftLeft]
      have hle : step ≤ d := by omega
      have hsub : d - step = Nat.log 2 b := by omega
      simp [hle, hsub, htb_b]
    · exact hbound _ (by simpa [d, Nat.add_assoc] using ha) (Bool.eq_false_iff.mpr ht)

private lemma natToPoly_polyRemBits {a b : ℕ} (hb : b ≠ 0) :
    natToPoly (polyRemBits a b) = natToPoly a % natToPoly b ∧
    polyRemBits a b < 2 ^ Nat.log 2 b := by
  unfold polyRemBits
  rw [if_neg hb]
  set r := polyRemLoop b (Nat.log 2 a + 1 - Nat.log 2 b) a
  have ha_lt : a < 2 ^ (Nat.log 2 b + (Nat.log 2 a + 1 - Nat.log 2 b)) := by
    have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by omega) a
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
  have hlt : r < 2 ^ Nat.log 2 b := polyRemLoop_lt b _ a hb ha_lt
  refine ⟨?_, hlt⟩
  have hmod : natToPoly r % natToPoly b = natToPoly a % natToPoly b :=
    natToPoly_polyRemLoop_modEq b (Nat.log 2 a + 1 - Nat.log 2 b) a
  have hlt_deg : (natToPoly r).degree < (natToPoly b).degree := by
    by_cases hr0 : r = 0
    · rw [hr0, natToPoly_zero, Polynomial.degree_zero,
        Polynomial.degree_eq_natDegree (natToPoly_ne_zero hb)]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree (natToPoly_ne_zero hr0),
        Polynomial.degree_eq_natDegree (natToPoly_ne_zero hb),
        natDegree_natToPoly hr0, natDegree_natToPoly hb]
      exact WithBot.coe_lt_coe.mpr ((Nat.log_lt_iff_lt_pow (by omega) hr0).mpr hlt)
  rw [← hmod, Polynomial.mod_eq_self_iff (natToPoly_ne_zero hb) |>.mpr hlt_deg]

/-- Multiplication in `𝔽₂[x]/(P)` on `ℕ` bitmasks (`< 2 ^ deg(P)`). -/
private def polyMulModBits (P a b : ℕ) : ℕ :=
  polyRemBits (polyMulBits a b) P

private lemma natToPoly_polyMulModBits {P a b : ℕ} (hP : P ≠ 0) :
    natToPoly (polyMulModBits P a b) = (natToPoly a * natToPoly b) % natToPoly P ∧
    polyMulModBits P a b < 2 ^ Nat.log 2 P := by
  unfold polyMulModBits
  have h := natToPoly_polyRemBits (a := polyMulBits a b) hP
  rw [natToPoly_polyMulBits] at h
  exact h

/-- Decidable irreducibility test on `ℕ` bitmasks for degree-`d` polynomials over `𝔽₂`:
`P ∈ [2^d, 2^{d+1})` and no `Q ∈ [2, 2^{d/2 + 1})` divides `P` in `𝔽₂[x]`. -/
private def isIrredPolyBits (d P : ℕ) : Bool :=
  decide (2 ^ d ≤ P ∧ P < 2 ^ (d + 1)) &&
    (List.range (2 ^ (d / 2 + 1))).all (fun Q => if Q < 2 then true else decide (polyRemBits P Q ≠ 0))

private lemma isIrredPolyBits_iff {d P : ℕ} (hd : 1 ≤ d) :
    isIrredPolyBits d P = true ↔
      (natToPoly P).natDegree = d ∧ Irreducible (natToPoly P) := by
  unfold isIrredPolyBits
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hge, hlt⟩, hnodiv⟩
    have hP0 : P ≠ 0 := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
      omega
    have hlogP : Nat.log 2 P = d := Nat.log_eq_of_pow_le_of_lt_pow hge hlt
    have hdegP : (natToPoly P).natDegree = d := (natDegree_natToPoly hP0).trans hlogP
    refine ⟨hdegP, ?_⟩
    rw [irreducible_iff]
    refine ⟨?_, ?_⟩
    · intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro f g hfg
      have hf0 : f ≠ 0 := by rintro rfl; simp at hfg; exact natToPoly_ne_zero hP0 hfg
      have hg0 : g ≠ 0 := by rintro rfl; simp at hfg; exact natToPoly_ne_zero hP0 hfg
      have hdeg_add : f.natDegree + g.natDegree = d := by
        rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdegP]
      by_contra hnu
      push Not at hnu
      have hfu : 1 ≤ f.natDegree := by
        by_contra h0; push Not at h0
        have hfdeg0 : f.natDegree = 0 := by omega
        have hfc : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hfdeg0
        have hc0 : f.coeff 0 ≠ 0 := by intro h; apply hf0; rw [hfc, h, map_zero]
        have h1 : f.coeff 0 = 1 := (zmod2_eq_zero_or_one _).resolve_left hc0
        exact hnu.1 (by rw [hfc, h1, map_one]; exact isUnit_one)
      have hgu : 1 ≤ g.natDegree := by
        by_contra h0; push Not at h0
        have hgdeg0 : g.natDegree = 0 := by omega
        have hgc : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgdeg0
        have hc0 : g.coeff 0 ≠ 0 := by intro h; apply hg0; rw [hgc, h, map_zero]
        have h1 : g.coeff 0 = 1 := (zmod2_eq_zero_or_one _).resolve_left hc0
        exact hnu.2 (by rw [hgc, h1, map_one]; exact isUnit_one)
      have hmin : f.natDegree ≤ d / 2 ∨ g.natDegree ≤ d / 2 := by omega
      have hdiv_small : ∀ q : Polynomial (ZMod 2), q ≠ 0 → 1 ≤ q.natDegree → q.natDegree ≤ d / 2 →
          q ∣ natToPoly P → False := by
        intro q hq0 hq1 hqd hqdvd
        obtain ⟨Q, hQeq, hQlt⟩ := polyToNat_exists q
        have hQlt' : Q < 2 ^ (d / 2 + 1) :=
          lt_of_lt_of_le (hQlt hq0) (Nat.pow_le_pow_right (by omega) (by omega))
        have hQge2 : 2 ≤ Q := by
          by_contra hlt2
          have hQ01 : Q = 0 ∨ Q = 1 := by omega
          rcases hQ01 with rfl | rfl
          · rw [natToPoly_zero] at hQeq; exact hq0 hQeq.symm
          · rw [natToPoly_one] at hQeq; rw [← hQeq, Polynomial.natDegree_one] at hq1; omega
        have hrem_ne := hnodiv Q hQlt'
        rw [if_neg (by omega), decide_eq_true_eq] at hrem_ne
        have hrem := (natToPoly_polyRemBits (a := P) (b := Q) (by omega)).1
        rw [hQeq, EuclideanDomain.mod_eq_zero.mpr hqdvd] at hrem
        exact hrem_ne (natToPoly_injective (hrem.trans natToPoly_zero.symm))
      rcases hmin with hfd | hgd
      · exact hdiv_small f hf0 hfu hfd ⟨g, hfg⟩
      · exact hdiv_small g hg0 hgu hgd ⟨f, by rw [mul_comm, ← hfg]⟩
  · rintro ⟨hdegP, hirr⟩
    have hP0 : P ≠ 0 := by
      intro h0; subst h0; rw [natToPoly_zero, Polynomial.natDegree_zero] at hdegP; omega
    have hlogP : Nat.log 2 P = d := by rw [← natDegree_natToPoly hP0, hdegP]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hlogP]; exact Nat.pow_log_le_self 2 hP0
    · rw [← hlogP]; exact Nat.lt_pow_succ_log_self (by omega) P
    · intro Q hQlt
      by_cases hQ2 : Q < 2
      · simp [hQ2]
      · rw [if_neg hQ2, decide_eq_true_eq]
        intro hrem0
        have hQ0 : Q ≠ 0 := by omega
        have hmod := (natToPoly_polyRemBits (a := P) (b := Q) hQ0).1
        rw [hrem0, natToPoly_zero] at hmod
        have hdvd : natToPoly Q ∣ natToPoly P :=
          EuclideanDomain.mod_eq_zero.mp hmod.symm
        have hQdeg_ge1 : 1 ≤ (natToPoly Q).natDegree := by
          rw [natDegree_natToPoly hQ0]
          exact (Nat.le_log_iff_pow_le (by omega) hQ0).mpr (by omega)
        have hQdeg_lt : (natToPoly Q).natDegree < d := by
          rw [natDegree_natToPoly hQ0]
          have hlogQ : Nat.log 2 Q < d / 2 + 1 := (Nat.log_lt_iff_lt_pow (by omega) hQ0).mpr hQlt
          omega
        rcases hirr.isUnit_or_isUnit (Classical.choose_spec hdvd) with hu | hu
        · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
        · have hquot := Classical.choose_spec hdvd
          have hq0 : Classical.choose hdvd ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hquot; exact natToPoly_ne_zero hP0 hquot
          have hqdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          have hadd := Polynomial.natDegree_mul (natToPoly_ne_zero hQ0) hq0
          rw [← hquot, hdegP, hqdeg0, add_zero] at hadd
          omega

private lemma exists_irredPolyBits (d : ℕ) (hd : 1 ≤ d) :
    ∃ P : ℕ, isIrredPolyBits d P = true := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd0 : d ≠ 0 := by omega
  let F := GaloisField 2 d
  have hfinrank : Module.finrank (ZMod 2) F = d := GaloisField.finrank 2 hd0
  let eF : (Fin d → ZMod 2) ≃ₗ[ZMod 2] F :=
    LinearEquiv.ofFinrankEq (Fin d → ZMod 2) F (by rw [Module.finrank_fin_fun, hfinrank])
  let _ : Fintype F := Fintype.ofEquiv (Fin d → ZMod 2) eF.toEquiv
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Fˣ)
  let p := minpoly (ZMod 2) (α : F)
  have hmem : ∀ x : F, x ∈ IntermediateField.adjoin (ZMod 2) {(α : F)} := by
    intro x
    by_cases hx : x = 0
    · subst hx; exact zero_mem _
    · let u : Fˣ := Units.mk0 x hx
      obtain ⟨n, hn⟩ := hα u
      have hx_eq : x = ((α : F) ^ n) := by
        have := congrArg (fun v : Fˣ => (v : F)) hn
        simpa [u] using this.symm
      rw [hx_eq]
      exact zpow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) n
  have htop : IntermediateField.adjoin (ZMod 2) {(α : F)} = ⊤ := by
    ext x; simp [hmem x]
  have hint : IsIntegral (ZMod 2) (α : F) := Algebra.IsIntegral.isIntegral _
  have hdeg : p.natDegree = d := by
    have h1 := IntermediateField.adjoin.finrank hint
    rw [htop, IntermediateField.finrank_top'] at h1
    exact h1.symm.trans hfinrank
  have hirr : Irreducible p := minpoly.irreducible hint
  obtain ⟨P, hPeq, _⟩ := polyToNat_exists p
  refine ⟨P, (isIrredPolyBits_iff hd).mpr ⟨hPeq.symm ▸ hdeg, hPeq.symm ▸ hirr⟩⟩

/-- Smallest irreducible degree-`d` polynomial over `𝔽₂` (as a `ℕ` bitmask `< 2^{d+1}`),
computed identically by trial division in `progH3`. -/
private def firstIrredPoly (d : ℕ) (hd : 1 ≤ d) : ℕ :=
  Nat.find (exists_irredPolyBits d hd)

private lemma firstIrredPoly_spec (d : ℕ) (hd : 1 ≤ d) :
    isIrredPolyBits d (firstIrredPoly d hd) = true :=
  Nat.find_spec (exists_irredPolyBits d hd)

private lemma firstIrredPoly_bounds (d : ℕ) (hd : 1 ≤ d) :
    2 ^ d ≤ firstIrredPoly d hd ∧ firstIrredPoly d hd < 2 ^ (d + 1) ∧
    (natToPoly (firstIrredPoly d hd)).natDegree = d ∧
    Irreducible (natToPoly (firstIrredPoly d hd)) := by
  have hsp := firstIrredPoly_spec d hd
  have h1 := (isIrredPolyBits_iff hd).mp hsp
  unfold isIrredPolyBits at hsp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp
  exact ⟨hsp.1.1, hsp.1.2, h1.1, h1.2⟩

/-! ## 1.3 Computable finite field `𝔽₂[x]/(P)` and explicit `𝔽_r^×` linear family -/

private lemma firstIrredPoly_ne_zero (d : ℕ) (hd : 1 ≤ d) : firstIrredPoly d hd ≠ 0 := by
  have hge := (firstIrredPoly_bounds d hd).1
  have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
  omega

private lemma firstIrredPoly_log (d : ℕ) (hd : 1 ≤ d) :
    Nat.log 2 (firstIrredPoly d hd) = d := by
  have hb := firstIrredPoly_bounds d hd
  exact Nat.log_eq_of_pow_le_of_lt_pow hb.1 hb.2.1

/-- Quotient field `𝔽₂[x]/(firstIrredPoly d hd)`. -/
private abbrev PolyField (d : ℕ) (hd : 1 ≤ d) :=
  AdjoinRoot (natToPoly (firstIrredPoly d hd))

private instance instFieldPolyField (d : ℕ) (hd : 1 ≤ d) : Field (PolyField d hd) :=
  letI : Fact (Irreducible (natToPoly (firstIrredPoly d hd))) :=
    ⟨(firstIrredPoly_bounds d hd).2.2.2⟩
  AdjoinRoot.instField

private def toPolyField (d : ℕ) (hd : 1 ≤ d) (a : ℕ) : PolyField d hd :=
  AdjoinRoot.mk (natToPoly (firstIrredPoly d hd)) (natToPoly a)

private lemma toPolyField_zero (d : ℕ) (hd : 1 ≤ d) : toPolyField d hd 0 = 0 := by
  simp [toPolyField, natToPoly_zero]

private lemma toPolyField_one (d : ℕ) (hd : 1 ≤ d) : toPolyField d hd 1 = 1 := by
  simp [toPolyField, natToPoly_one]

private lemma toPolyField_xor (d : ℕ) (hd : 1 ≤ d) (a b : ℕ) :
    toPolyField d hd (a ^^^ b) = toPolyField d hd a + toPolyField d hd b := by
  simp [toPolyField, natToPoly_xor, map_add]

private lemma toPolyField_polyMulModBits (d : ℕ) (hd : 1 ≤ d) (a b : ℕ) :
    toPolyField d hd (polyMulModBits (firstIrredPoly d hd) a b) =
      toPolyField d hd a * toPolyField d hd b := by
  unfold toPolyField
  have hP0 := firstIrredPoly_ne_zero d hd
  rw [(natToPoly_polyMulModBits hP0).1, ← map_mul]
  rw [AdjoinRoot.mk_eq_mk]
  have hdiv : natToPoly (firstIrredPoly d hd) ∣
      (natToPoly a * natToPoly b) % natToPoly (firstIrredPoly d hd) -
        natToPoly a * natToPoly b := by
    have hq := EuclideanDomain.div_add_mod (natToPoly a * natToPoly b)
      (natToPoly (firstIrredPoly d hd))
    refine ⟨-(natToPoly a * natToPoly b / natToPoly (firstIrredPoly d hd)), ?_⟩
    linear_combination hq
  exact hdiv

private lemma nat_xor_eq_zero {a b : ℕ} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun x => Nat.testBit x i) h
    rw [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases ha : Nat.testBit a i <;> cases hb : Nat.testBit b i <;> simp [ha, hb] at hi ⊢
  · rintro rfl; exact Nat.xor_self a

private lemma toPolyField_injOn (d : ℕ) (hd : 1 ≤ d) {a b : ℕ}
    (ha : a < 2 ^ d) (hb : b < 2 ^ d) (h : toPolyField d hd a = toPolyField d hd b) :
    a = b := by
  unfold toPolyField at h
  rw [AdjoinRoot.mk_eq_mk] at h
  have hdiff : natToPoly a - natToPoly b = natToPoly (a ^^^ b) := by
    rw [natToPoly_xor]
    ext i
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add]
    have h1 := zmod2_eq_zero_or_one ((natToPoly a).coeff i)
    have h2 := zmod2_eq_zero_or_one ((natToPoly b).coeff i)
    rcases h1 with ha' | ha' <;> rcases h2 with hb' | hb' <;> (simp [ha', hb']; try decide)
  rw [hdiff] at h
  have hlt : a ^^^ b < 2 ^ d := Nat.xor_lt_two_pow ha hb
  by_cases h0 : a ^^^ b = 0
  · exact nat_xor_eq_zero.mp h0
  · exfalso
    have hdeg_ab : (natToPoly (a ^^^ b)).natDegree < d := by
      rw [natDegree_natToPoly h0]
      exact (Nat.log_lt_iff_lt_pow (by omega) h0).mpr hlt
    have hdeg_P : (natToPoly (firstIrredPoly d hd)).natDegree = d :=
      (firstIrredPoly_bounds d hd).2.2.1
    have hle := Polynomial.natDegree_le_of_dvd h (natToPoly_ne_zero h0)
    omega

private lemma toPolyField_eq_zero_iff (d : ℕ) (hd : 1 ≤ d) {a : ℕ} (ha : a < 2 ^ d) :
    toPolyField d hd a = 0 ↔ a = 0 := by
  constructor
  · intro h
    rw [← toPolyField_zero d hd] at h
    exact toPolyField_injOn d hd ha (by positivity) h
  · rintro rfl; exact toPolyField_zero d hd

private lemma toPolyField_surj (d : ℕ) (hd : 1 ≤ d) (z : PolyField d hd) :
    ∃ a : ℕ, a < 2 ^ d ∧ toPolyField d hd a = z := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  set q := p % natToPoly (firstIrredPoly d hd)
  obtain ⟨a, ha_eq, ha_lt⟩ := polyToNat_exists q
  have hP0 := firstIrredPoly_ne_zero d hd
  have hdegP := (firstIrredPoly_bounds d hd).2.2.1
  have halt : a < 2 ^ d := by
    by_cases hq0 : q = 0
    · have ha0 : a = 0 := natToPoly_injective (ha_eq.trans (hq0.trans natToPoly_zero.symm))
      rw [ha0]; positivity
    · have hqdeg : q.natDegree < d := by
        have hlt := Polynomial.degree_mod_lt p (natToPoly_ne_zero hP0)
        rw [Polynomial.degree_eq_natDegree hq0,
          Polynomial.degree_eq_natDegree (natToPoly_ne_zero hP0), hdegP] at hlt
        exact WithBot.coe_lt_coe.mp hlt
      exact lt_of_lt_of_le (ha_lt hq0) (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨a, halt, ?_⟩
  unfold toPolyField
  rw [ha_eq, AdjoinRoot.mk_eq_mk]
  have hdiv := EuclideanDomain.div_add_mod p (natToPoly (firstIrredPoly d hd))
  refine ⟨-(p / natToPoly (firstIrredPoly d hd)), ?_⟩
  linear_combination hdiv

private lemma polyMulModBits_lt (d : ℕ) (hd : 1 ≤ d) (a b : ℕ) :
    polyMulModBits (firstIrredPoly d hd) a b < 2 ^ d := by
  have h := (natToPoly_polyMulModBits (firstIrredPoly_ne_zero d hd) (a := a) (b := b)).2
  rwa [firstIrredPoly_log d hd] at h

private lemma polyMulModBits_xor_right (d : ℕ) (hd : 1 ≤ d) (a x y : ℕ) :
    polyMulModBits (firstIrredPoly d hd) a (x ^^^ y) =
      polyMulModBits (firstIrredPoly d hd) a x ^^^ polyMulModBits (firstIrredPoly d hd) a y := by
  apply toPolyField_injOn d hd (polyMulModBits_lt d hd _ _)
    (Nat.xor_lt_two_pow (polyMulModBits_lt d hd _ _) (polyMulModBits_lt d hd _ _))
  rw [toPolyField_xor, toPolyField_polyMulModBits, toPolyField_polyMulModBits,
    toPolyField_polyMulModBits, toPolyField_xor, mul_add]

private lemma polyMulModBits_comm (d : ℕ) (hd : 1 ≤ d) (a b : ℕ) :
    polyMulModBits (firstIrredPoly d hd) a b = polyMulModBits (firstIrredPoly d hd) b a := by
  apply toPolyField_injOn d hd (polyMulModBits_lt d hd _ _) (polyMulModBits_lt d hd _ _)
  rw [toPolyField_polyMulModBits, toPolyField_polyMulModBits, mul_comm]

private lemma polyMulModBits_assoc (d : ℕ) (hd : 1 ≤ d) (a b c : ℕ) :
    polyMulModBits (firstIrredPoly d hd) (polyMulModBits (firstIrredPoly d hd) a b) c =
      polyMulModBits (firstIrredPoly d hd) a (polyMulModBits (firstIrredPoly d hd) b c) := by
  apply toPolyField_injOn d hd (polyMulModBits_lt d hd _ _) (polyMulModBits_lt d hd _ _)
  simp only [toPolyField_polyMulModBits, mul_assoc]

/-- Multiplicative inverse in `𝔽₂[x]/(firstIrredPoly d hd)` for `1 ≤ a < 2^d`. -/
private def polyInvBits (d : ℕ) (hd : 1 ≤ d) (a : ℕ) : ℕ :=
  if 1 ≤ a ∧ a < 2 ^ d then
    Classical.choose (toPolyField_surj d hd (toPolyField d hd a)⁻¹)
  else 0

private lemma polyInvBits_spec (d : ℕ) (hd : 1 ≤ d) {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a < 2 ^ d) :
    1 ≤ polyInvBits d hd a ∧ polyInvBits d hd a < 2 ^ d ∧
    polyMulModBits (firstIrredPoly d hd) a (polyInvBits d hd a) = 1 ∧
    polyMulModBits (firstIrredPoly d hd) (polyInvBits d hd a) a = 1 := by
  have ha_ne : toPolyField d hd a ≠ 0 := by
    rw [ne_eq, toPolyField_eq_zero_iff d hd ha2]; omega
  unfold polyInvBits
  rw [if_pos ⟨ha1, ha2⟩]
  set b := Classical.choose (toPolyField_surj d hd (toPolyField d hd a)⁻¹)
  have hb : b < 2 ^ d ∧ toPolyField d hd b = (toPolyField d hd a)⁻¹ :=
    Classical.choose_spec (toPolyField_surj d hd (toPolyField d hd a)⁻¹)
  have hab : polyMulModBits (firstIrredPoly d hd) a b = 1 := by
    apply toPolyField_injOn d hd (polyMulModBits_lt d hd _ _) (by
      have : 1 < 2 ^ d := Nat.one_lt_pow (by omega) (by omega); omega)
    rw [toPolyField_polyMulModBits, hb.2, mul_inv_cancel₀ ha_ne, toPolyField_one]
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0
    have hb0 : b = 0 := by omega
    rw [hb0, toPolyField_zero] at hb
    exact inv_ne_zero ha_ne hb.2.symm
  exact ⟨hb1, hb.1, hab, by rw [polyMulModBits_comm, hab]⟩

/-- Explicit `𝔽_r^×` linear bijection on `Fin (2 ^ ϱ)` (`α : Fin (2 ^ ϱ - 1)` stands for `α.1 + 1`). -/
private def alphaPerm (ϱ : ℕ) (hϱ : 1 ≤ ϱ) (α : Fin (2 ^ ϱ - 1)) :
    Equiv.Perm (Fin (2 ^ ϱ)) where
  toFun i := ⟨polyMulModBits (firstIrredPoly ϱ hϱ) (α.1 + 1) i.1, polyMulModBits_lt ϱ hϱ _ _⟩
  invFun i := ⟨polyMulModBits (firstIrredPoly ϱ hϱ) (polyInvBits ϱ hϱ (α.1 + 1)) i.1,
    polyMulModBits_lt ϱ hϱ _ _⟩
  left_inv i := by
    ext
    have hinv := polyInvBits_spec ϱ hϱ (a := α.1 + 1) (by omega) (by omega)
    simp only
    rw [← polyMulModBits_assoc, hinv.2.2.2]
    apply toPolyField_injOn ϱ hϱ (polyMulModBits_lt ϱ hϱ _ _) i.2
    rw [toPolyField_polyMulModBits, toPolyField_one, one_mul]
  right_inv i := by
    ext
    have hinv := polyInvBits_spec ϱ hϱ (a := α.1 + 1) (by omega) (by omega)
    simp only
    rw [← polyMulModBits_assoc, hinv.2.2.1]
    apply toPolyField_injOn ϱ hϱ (polyMulModBits_lt ϱ hϱ _ _) i.2
    rw [toPolyField_polyMulModBits, toPolyField_one, one_mul]

/-- Exact collision count for `α ∈ 𝔽_r^×`: for any `i ≠ i'` (`< 2^ϱ`) and `j ≤ ϱ`, the number
of `α` placing `alphaPerm α i` and `alphaPerm α i'` in the same depth-`j` dyadic interval
(identical high `j` bits, i.e. `x >>> (ϱ - j) = y >>> (ϱ - j)`) is `2 ^ (ϱ - j) - 1`. -/
private lemma card_alphaPerm_same_interval (ϱ : ℕ) (hϱ : 1 ≤ ϱ) (j : ℕ) (_hj : j ≤ ϱ)
    (i i' : Fin (2 ^ ϱ)) (hne : i ≠ i') :
    (Finset.univ.filter fun α : Fin (2 ^ ϱ - 1) =>
      (alphaPerm ϱ hϱ α i).1 >>> (ϱ - j) = (alphaPerm ϱ hϱ α i').1 >>> (ϱ - j)).card =
      2 ^ (ϱ - j) - 1 := by
  have hd_ne : i.1 ^^^ i'.1 ≠ 0 := by
    intro h0; exact hne (Fin.ext (nat_xor_eq_zero.mp h0))
  have hd_lt : i.1 ^^^ i'.1 < 2 ^ ϱ := Nat.xor_lt_two_pow i.2 i'.2
  have hsame : ∀ a b : ℕ, a < 2 ^ ϱ → b < 2 ^ ϱ →
      (a >>> (ϱ - j) = b >>> (ϱ - j) ↔ (a ^^^ b) < 2 ^ (ϱ - j)) := by
    intro a b ha hb
    constructor
    · intro hsh
      by_contra hge; push Not at hge
      have hne0 : (a ^^^ b) >>> (ϱ - j) ≠ 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        have := Nat.div_pos hge (by positivity : 0 < 2 ^ (ϱ - j))
        omega
      rw [Nat.shiftRight_xor_distrib, hsh, Nat.xor_self] at hne0
      exact hne0 rfl
    · intro hlt
      apply nat_xor_eq_zero.mp
      rw [← Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt hlt
  have hfilt : (Finset.univ.filter fun α : Fin (2 ^ ϱ - 1) =>
      (alphaPerm ϱ hϱ α i).1 >>> (ϱ - j) = (alphaPerm ϱ hϱ α i').1 >>> (ϱ - j)) =
      Finset.univ.filter fun α : Fin (2 ^ ϱ - 1) =>
        polyMulModBits (firstIrredPoly ϱ hϱ) (α.1 + 1) (i.1 ^^^ i'.1) < 2 ^ (ϱ - j) := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change polyMulModBits (firstIrredPoly ϱ hϱ) (α.1 + 1) i.1 >>> (ϱ - j) =
        polyMulModBits (firstIrredPoly ϱ hϱ) (α.1 + 1) i'.1 >>> (ϱ - j) ↔ _
    rw [hsame _ _ (polyMulModBits_lt ϱ hϱ _ _) (polyMulModBits_lt ϱ hϱ _ _),
      ← polyMulModBits_xor_right]
  rw [hfilt]
  -- Biject with `{ y ∈ Finset.Ico 1 (2 ^ (ϱ - j)) }` via `y = (α + 1) * (i ^^^ i')`
  have hcard_ico : (Finset.Ico 1 (2 ^ (ϱ - j))).card = 2 ^ (ϱ - j) - 1 := by simp
  rw [← hcard_ico]
  refine Finset.card_bij
    (fun α _ => polyMulModBits (firstIrredPoly ϱ hϱ) (α.1 + 1) (i.1 ^^^ i'.1))
    ?_ ?_ ?_
  · intro α hα
    have hlt := (Finset.mem_filter.mp hα).2
    refine Finset.mem_Ico.mpr ⟨?_, hlt⟩
    by_contra h0; push Not at h0
    have hy0 : polyMulModBits (firstIrredPoly ϱ hϱ) (α.1 + 1) (i.1 ^^^ i'.1) = 0 := by omega
    have hpf := toPolyField_polyMulModBits ϱ hϱ (α.1 + 1) (i.1 ^^^ i'.1)
    rw [hy0, toPolyField_zero] at hpf
    rcases mul_eq_zero.mp hpf.symm with h1 | h2
    · have := (toPolyField_eq_zero_iff ϱ hϱ (by omega)).mp h1; omega
    · exact hd_ne ((toPolyField_eq_zero_iff ϱ hϱ hd_lt).mp h2)
  · intro α₁ _ α₂ _ hEq
    have hpf1 := toPolyField_polyMulModBits ϱ hϱ (α₁.1 + 1) (i.1 ^^^ i'.1)
    have hpf2 := toPolyField_polyMulModBits ϱ hϱ (α₂.1 + 1) (i.1 ^^^ i'.1)
    have hmul : toPolyField ϱ hϱ (α₁.1 + 1) * toPolyField ϱ hϱ (i.1 ^^^ i'.1) =
        toPolyField ϱ hϱ (α₂.1 + 1) * toPolyField ϱ hϱ (i.1 ^^^ i'.1) := by
      rw [← hpf1, ← hpf2, hEq]
    have hd_nz : toPolyField ϱ hϱ (i.1 ^^^ i'.1) ≠ 0 := by
      rw [ne_eq, toPolyField_eq_zero_iff ϱ hϱ hd_lt]; exact hd_ne
    have hα_eq := mul_right_cancel₀ hd_nz hmul
    have hval := toPolyField_injOn ϱ hϱ (by omega) (by omega) hα_eq
    exact Fin.ext (by omega)
  · intro y hy
    have hy1 : 1 ≤ y := (Finset.mem_Ico.mp hy).1
    have hy2 : y < 2 ^ (ϱ - j) := (Finset.mem_Ico.mp hy).2
    have hy_lt : y < 2 ^ ϱ := lt_of_lt_of_le hy2 (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
    have hinv := polyInvBits_spec ϱ hϱ (a := i.1 ^^^ i'.1) (by omega) hd_lt
    set a := polyMulModBits (firstIrredPoly ϱ hϱ) y (polyInvBits ϱ hϱ (i.1 ^^^ i'.1))
    have ha_lt : a < 2 ^ ϱ := polyMulModBits_lt ϱ hϱ _ _
    have ha_pos : 1 ≤ a := by
      by_contra h0; push Not at h0
      have ha0 : a = 0 := by omega
      have hpf : toPolyField ϱ hϱ a =
          toPolyField ϱ hϱ y * toPolyField ϱ hϱ (polyInvBits ϱ hϱ (i.1 ^^^ i'.1)) :=
        toPolyField_polyMulModBits ϱ hϱ y (polyInvBits ϱ hϱ (i.1 ^^^ i'.1))
      rw [ha0, toPolyField_zero] at hpf
      rcases mul_eq_zero.mp hpf.symm with h1 | h2
      · have := (toPolyField_eq_zero_iff ϱ hϱ hy_lt).mp h1; omega
      · have := (toPolyField_eq_zero_iff ϱ hϱ hinv.2.1).mp h2; omega
    have hprod : polyMulModBits (firstIrredPoly ϱ hϱ) a (i.1 ^^^ i'.1) = y := by
      dsimp only [a]
      rw [polyMulModBits_assoc, hinv.2.2.2]
      apply toPolyField_injOn ϱ hϱ (polyMulModBits_lt ϱ hϱ _ _) hy_lt
      rw [toPolyField_polyMulModBits, toPolyField_one, mul_one]
    refine ⟨⟨a - 1, by omega⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have : a - 1 + 1 = a := by omega
      rw [this, hprod]
      exact hy2
    · have : a - 1 + 1 = a := by omega
      rw [this, hprod]

private lemma prob_alphaPerm_same_interval (ϱ : ℕ) (hϱ : 1 ≤ ϱ) (j : ℕ) (hj : j ≤ ϱ)
    (i i' : Fin (2 ^ ϱ)) (hne : i ≠ i') :
    ((Finset.univ.filter fun α : Fin (2 ^ ϱ - 1) =>
      (alphaPerm ϱ hϱ α i).1 >>> (ϱ - j) = (alphaPerm ϱ hϱ α i').1 >>> (ϱ - j)).card : ℝ) /
      ((2 ^ ϱ - 1 : ℕ) : ℝ) ≤ (2 ^ j : ℝ)⁻¹ := by
  rw [card_alphaPerm_same_interval ϱ hϱ j hj i i' hne]
  have h1 : 1 ≤ 2 ^ (ϱ - j) := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ 2 ^ ϱ := Nat.one_le_pow _ _ (by omega)
  have h2ϱ_gt1 : 1 < 2 ^ ϱ := Nat.one_lt_pow (by omega) (by omega)
  have hden_pos : (0 : ℝ) < ((2 ^ ϱ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ ϱ - 1)
  have h2j_pos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  rw [div_le_iff₀ hden_pos, le_inv_mul_iff₀ h2j_pos]
  have hcast1 : ((2 ^ (ϱ - j) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (ϱ - j) - 1 := by
    rw [Nat.cast_sub h1]; simp
  have hcast2 : ((2 ^ ϱ - 1 : ℕ) : ℝ) = (2 : ℝ) ^ ϱ - 1 := by
    rw [Nat.cast_sub h2]; simp
  rw [hcast1, hcast2]
  have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ (ϱ - j) = (2 : ℝ) ^ ϱ := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.one_le_pow j 2 (by omega)
  nlinarith only [hpow, h2j_ge1]

/-! ## 1.4 Computable bit-parity, transpose-multiplication, and explicit mixing family `ℋ_expl` -/

/-- Parity (mod 2 popcount) of the low `n` bits of `m`. -/
private def bitParity : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, m => xor (bitParity n m) (Nat.testBit m n)

private lemma bitParity_zero (n : ℕ) : bitParity n 0 = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitParity, ih]

private lemma polyMulModBits_zero_right (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    polyMulModBits (firstIrredPoly d hd) c 0 = 0 := by
  apply toPolyField_injOn d hd (polyMulModBits_lt d hd _ _) (by positivity)
  rw [toPolyField_polyMulModBits, toPolyField_zero, mul_zero]

private lemma bitParity_eq_dotProduct {n : ℕ} (a b : ℕ) :
    (if bitParity n (a &&& b) then (1 : ZMod 2) else 0) =
      ∑ i : Fin n, (if Nat.testBit a i.1 then (1 : ZMod 2) else 0) *
        (if Nat.testBit b i.1 then (1 : ZMod 2) else 0) := by
  induction n with
  | zero => simp [bitParity]
  | succ n ih =>
    rw [bitParity, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.testBit_and]
    rw [← ih]
    have hbool : ∀ p x y : Bool,
        (if (p ^^ (x && y)) = true then (1 : ZMod 2) else 0) =
          (if p = true then 1 else 0) +
            (if x = true then 1 else 0) * (if y = true then 1 else 0) := by
      intro p x y; cases p <;> cases x <;> cases y <;> decide
    exact hbool _ _ _

private lemma bitParity_xor (n a b : ℕ) :
    bitParity n (a ^^^ b) = xor (bitParity n a) (bitParity n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bitParity, ih, Nat.testBit_xor]
    cases bitParity n a <;> cases bitParity n b <;> cases Nat.testBit a n <;>
      cases Nat.testBit b n <;> decide

private lemma bitParity_and_xor_right (n a x y : ℕ) :
    bitParity n (a &&& (x ^^^ y)) = xor (bitParity n (a &&& x)) (bitParity n (a &&& y)) := by
  rw [Nat.and_xor_distrib_left, bitParity_xor]

private lemma bitParity_and_xor_left (n a b x : ℕ) :
    bitParity n ((a ^^^ b) &&& x) = xor (bitParity n (a &&& x)) (bitParity n (b &&& x)) := by
  rw [Nat.and_xor_distrib_right, bitParity_xor]

/-- Transpose of multiplication by `c` in `𝔽₂[x]/(P)` (degree `d`):
bit `k < d` of `polyMulTransBits d P c z` is `bitParity d (polyMulModBits P c (1 <<< k) &&& z)`. -/
private def polyMulTransBits (d P c z : ℕ) : ℕ :=
  ∑ k ∈ Finset.range d,
    if bitParity d (polyMulModBits P c (1 <<< k) &&& z) then 2 ^ k else 0

private lemma polyMulTransBits_lt (d P c z : ℕ) :
    polyMulTransBits d P c z < 2 ^ d := by
  have heq : bitsToNat (fun k : Fin d => bitParity d (polyMulModBits P c (1 <<< k.1) &&& z)) =
      polyMulTransBits d P c z := by
    unfold bitsToNat polyMulTransBits
    dsimp only
    rw [Fin.sum_univ_eq_sum_range (fun k => if bitParity d (polyMulModBits P c (1 <<< k) &&& z) then 2 ^ k else 0) d]
  rw [← heq]
  exact bitsToNat_lt _

private lemma testBit_polyMulTransBits (d P c z : ℕ) {k : ℕ} (hk : k < d) :
    Nat.testBit (polyMulTransBits d P c z) k =
      bitParity d (polyMulModBits P c (1 <<< k) &&& z) := by
  have heq : bitsToNat (fun i : Fin d => bitParity d (polyMulModBits P c (1 <<< i.1) &&& z)) =
      polyMulTransBits d P c z := by
    unfold bitsToNat polyMulTransBits
    dsimp only
    rw [Fin.sum_univ_eq_sum_range (fun k => if bitParity d (polyMulModBits P c (1 <<< k) &&& z) then 2 ^ k else 0) d]
  have h := congrFun (natToBits_bitsToNat
    (fun i : Fin d => bitParity d (polyMulModBits P c (1 <<< i.1) &&& z))) ⟨k, hk⟩
  rw [heq] at h
  exact h

private lemma bitParity_polyMulTransBits (d : ℕ) (hd : 1 ≤ d) (c b z : ℕ) (hb : b < 2 ^ d) :
    bitParity d (b &&& polyMulTransBits d (firstIrredPoly d hd) c z) =
      bitParity d (polyMulModBits (firstIrredPoly d hd) c b &&& z) := by
  set P := firstIrredPoly d hd
  have h1 : ∀ m : ℕ, m ≤ d →
      bitParity m (b &&& polyMulTransBits d P c z) =
        bitParity d (polyMulModBits P c (b % 2 ^ m) &&& z) := by
    intro m hm
    induction m with
    | zero =>
      simp only [bitParity, pow_zero, Nat.mod_one]
      rw [show P = firstIrredPoly d hd from rfl, polyMulModBits_zero_right d hd c,
        Nat.zero_and, bitParity_zero]
    | succ m ih =>
      rw [bitParity, ih (by omega), Nat.testBit_and,
        testBit_polyMulTransBits d P c z (by omega)]
      have hsplit : b % 2 ^ (m + 1) = (b % 2 ^ m) ^^^ (if Nat.testBit b m then 1 <<< m else 0) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        by_cases him : i < m
        · have him1 : i < m + 1 := by omega
          have hbit0 : Nat.testBit (if Nat.testBit b m then 1 <<< m else 0) i = false := by
            split_ifs
            · rw [Nat.testBit_shiftLeft]; simp [show ¬ m ≤ i by omega]
            · simp
          simp [him, him1, hbit0]
        · by_cases heq : i = m
          · rw [heq]
            have hbit : Nat.testBit (if Nat.testBit b m then 1 <<< m else 0) m = Nat.testBit b m := by
              cases hbm : Nat.testBit b m
              · simp
              · simp [Nat.testBit_shiftLeft]
            simp [hbit]
          · have hge1 : ¬ i < m + 1 := by omega
            have hbit0 : Nat.testBit (if Nat.testBit b m then 1 <<< m else 0) i = false := by
              split_ifs
              · rw [Nat.testBit_shiftLeft]
                have hle : m ≤ i := by omega
                have hpos : 0 < i - m := by omega
                simp only [hle, decide_true, Bool.true_and]
                exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
                  (Nat.pow_le_pow_right (by omega) hpos))
              · simp
            simp [him, hge1, hbit0]
      rw [hsplit, show P = firstIrredPoly d hd from rfl, polyMulModBits_xor_right d hd,
        bitParity_and_xor_left]
      cases hbm : Nat.testBit b m
      · simp [polyMulModBits_zero_right d hd c, bitParity_zero]
      · simp
  have hmod : b % 2 ^ d = b := Nat.mod_eq_of_lt hb
  simpa [hmod] using h1 d le_rfl

private lemma polyMulTransBits_xor (d P c x y : ℕ) :
    polyMulTransBits d P c (x ^^^ y) =
      polyMulTransBits d P c x ^^^ polyMulTransBits d P c y := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  by_cases hk : k < d
  · rw [testBit_polyMulTransBits d P c _ hk, testBit_polyMulTransBits d P c _ hk,
      testBit_polyMulTransBits d P c _ hk, bitParity_and_xor_right]
  · have hdk : d ≤ k := by omega
    have h1 := Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le (polyMulTransBits_lt d P c (x ^^^ y)) (Nat.pow_le_pow_right (by omega) hdk))
    have h2 := Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le (polyMulTransBits_lt d P c x) (Nat.pow_le_pow_right (by omega) hdk))
    have h3 := Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le (polyMulTransBits_lt d P c y) (Nat.pow_le_pow_right (by omega) hdk))
    rw [h1, h2, h3]; rfl

/-- Power `α ^ m` in `𝔽₂[x]/(P)` on `ℕ` bitmasks. -/
private def polyPowModBits (P α : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => polyMulModBits P (polyPowModBits P α m) α

private lemma toPolyField_polyPowModBits (d : ℕ) (hd : 1 ≤ d) (α m : ℕ) :
    toPolyField d hd (polyPowModBits (firstIrredPoly d hd) α m) =
      (toPolyField d hd α) ^ m := by
  induction m with
  | zero => simp [polyPowModBits, toPolyField_one]
  | succ m ih =>
    simp only [polyPowModBits, toPolyField_polyMulModBits, ih, pow_succ]

/-- Explicit forward map `M_{u, α}` on `b < 2 ^ μ`:
splits `b` into `L` chunks of `ρ'` bits (`b_0` low, `b_1 .. b_{L-1}` high), keeps `b_hi` fixed,
and maps `b_0 ↦ u * (b_0 + α b_1 + ... + α^{L-1} b_{L-1})` in `𝔽₂[x]/(P)`. -/
private def mixFwd (_μ ρ' P L u α b : ℕ) : ℕ :=
  let sumLow : ℕ :=
    (List.range L).foldl
      (fun acc m =>
        let bm := (b >>> (m * ρ')) % 2 ^ ρ'
        acc ^^^ polyMulModBits P (polyPowModBits P α m) bm) 0
  let lowOut := polyMulModBits P u sumLow
  ((b >>> ρ') <<< ρ') ^^^ lowOut

/-- Explicit inverse-transpose `Θ_{v, α} = (M_{v⁻¹, α}ᵀ)⁻¹` on `x < 2 ^ μ`:
maps low `ρ'` bits `x_0 ↦ mulT(v, x_0)` and adds `mulT(α^m, x_0)` to each high chunk `x_m` (`m ≥ 1`),
truncated to `< 2 ^ μ`. Pure computable bit operations directly matching `progH3`! -/
private def mixTheta (μ ρ' P L v α x : ℕ) : ℕ :=
  let x0 := x % 2 ^ ρ'
  let y0 := polyMulTransBits ρ' P v x0
  let yHi :=
    (List.range (L - 1)).foldl
      (fun acc m' =>
        let m := m' + 1
        let shift := m * ρ'
        let mask := polyMulTransBits ρ' P (polyPowModBits P α m) x0
        acc ^^^ (mask <<< shift)) ((x >>> ρ') <<< ρ')
  (yHi ^^^ y0) % 2 ^ μ

/-! ## 1.5 Affine coloring `(φ, b₀)` expectation and variance bounds -/

/-- Affine color of `i < 2^ϱ`: `true` (thick) iff `⟨φ, i⟩ ⊕ b₀ = true`. -/
private def affineColor (ϱ : ℕ) (φ : ℕ) (b₀ : Bool) (i : ℕ) : Bool :=
  xor (bitParity ϱ (φ &&& i)) b₀

private def affineSign (ϱ : ℕ) (φ : ℕ) (b₀ : Bool) (i : ℕ) : ℝ :=
  if affineColor ϱ φ b₀ i then 1 else -1

/-- For any nonzero `d < 2^ϱ`, `bitParity ϱ (φ &&& d)` is `false` for half of `φ < 2^ϱ`. -/
private lemma card_bitParity_false (ϱ : ℕ) {d : ℕ} (hd0 : d ≠ 0) (hd_lt : d < 2 ^ ϱ) :
    (Finset.univ.filter fun φ : Fin (2 ^ ϱ) => bitParity ϱ (φ.1 &&& d) = false).card =
      2 ^ ϱ / 2 ∧
    (Finset.univ.filter fun φ : Fin (2 ^ ϱ) => bitParity ϱ (φ.1 &&& d) = true).card =
      2 ^ ϱ / 2 := by
  have hex : ∃ k : ℕ, k < ϱ ∧ Nat.testBit d k = true := by
    by_contra hall
    push Not at hall
    apply hd0
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    by_cases hk : k < ϱ
    · exact Bool.eq_false_iff.mpr (hall k hk)
    · exact Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le hd_lt (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨k, hk_lt, hk_tb⟩ := hex
  have hflip_lt : ∀ φ : Fin (2 ^ ϱ), φ.1 ^^^ (2 ^ k) < 2 ^ ϱ := fun φ =>
    Nat.xor_lt_two_pow φ.2 (Nat.pow_lt_pow_right (by omega) hk_lt)
  have hflip_par : ∀ φ : Fin (2 ^ ϱ),
      bitParity ϱ ((φ.1 ^^^ (2 ^ k)) &&& d) = !(bitParity ϱ (φ.1 &&& d)) := by
    intro φ
    rw [bitParity_and_xor_left]
    have hpar_k : bitParity ϱ (2 ^ k &&& d) = true := by
      have h1 : ∀ n : ℕ, bitParity n (2 ^ k &&& d) = decide (k < n) := by
        intro n
        induction n with
        | zero => simp [bitParity]
        | succ n ih =>
          rw [bitParity, ih, Nat.testBit_and]
          by_cases hkn : k = n
          · subst hkn
            have htk : Nat.testBit (2 ^ k) k = true := by simp
            simp [htk, hk_tb]
          · have htk : Nat.testBit (2 ^ k) n = false := by
              rw [Nat.testBit_two_pow]; exact decide_eq_false hkn
            simp only [htk, Bool.false_and, Bool.xor_false]
            congr 1; exact propext (by omega)
      simpa [hk_lt] using h1 ϱ
    rw [hpar_k]
    cases bitParity ϱ (φ.1 &&& d) <;> rfl
  have hbij :
      (Finset.univ.filter fun φ : Fin (2 ^ ϱ) => bitParity ϱ (φ.1 &&& d) = false).card =
      (Finset.univ.filter fun φ : Fin (2 ^ ϱ) => bitParity ϱ (φ.1 &&& d) = true).card := by
    refine Finset.card_bij (fun φ _ => ⟨φ.1 ^^^ 2 ^ k, hflip_lt φ⟩) ?_ ?_ ?_
    · intro φ hφ
      have hf := (Finset.mem_filter.mp hφ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [hflip_par φ, hf]
    · intro φ₁ _ φ₂ _ hEq
      have hv : φ₁.1 ^^^ 2 ^ k = φ₂.1 ^^^ 2 ^ k := congrArg Fin.val hEq
      have := congrArg (fun x => x ^^^ 2 ^ k) hv
      simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
      exact Fin.ext this
    · intro ψ hψ
      have ht := (Finset.mem_filter.mp hψ).2
      refine ⟨⟨ψ.1 ^^^ 2 ^ k, hflip_lt ψ⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp [hflip_par ψ, ht]
      · ext; simp
  have htot :
      (Finset.univ.filter fun φ : Fin (2 ^ ϱ) => bitParity ϱ (φ.1 &&& d) = false).card +
      (Finset.univ.filter fun φ : Fin (2 ^ ϱ) => bitParity ϱ (φ.1 &&& d) = true).card = 2 ^ ϱ := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ ϱ))))
      (p := fun φ : Fin (2 ^ ϱ) => bitParity ϱ (φ.1 &&& d) = false)
    have h2 : (Finset.univ.filter fun φ : Fin (2 ^ ϱ) => ¬bitParity ϱ (φ.1 &&& d) = false) =
        Finset.univ.filter fun φ : Fin (2 ^ ϱ) => bitParity ϱ (φ.1 &&& d) = true := by
      ext φ; simp
    rw [h2, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hϱ1 : 1 ≤ ϱ := by omega
  have heven : 2 ∣ 2 ^ ϱ := by
    have : ϱ = (ϱ - 1) + 1 := by omega
    rw [this, pow_succ']; exact dvd_mul_right 2 _
  omega

/-- Pairwise orthogonality of `affineSign`: for `i ≠ i'`, `∑_{φ, b₀} s(i) s(i') = 0`. -/
private lemma sum_affineSign_mul_ne (ϱ : ℕ) (_hϱ : 1 ≤ ϱ) {i i' : ℕ}
    (hi : i < 2 ^ ϱ) (hi' : i' < 2 ^ ϱ) (hne : i ≠ i') :
    ∑ p : Fin (2 ^ ϱ) × Bool, affineSign ϱ p.1.1 p.2 i * affineSign ϱ p.1.1 p.2 i' = 0 := by
  have hprod : ∀ (φ : Fin (2 ^ ϱ)) (b₀ : Bool),
      affineSign ϱ φ.1 b₀ i * affineSign ϱ φ.1 b₀ i' =
        if bitParity ϱ (φ.1 &&& (i ^^^ i')) = false then 1 else -1 := by
    intro φ b₀
    unfold affineSign affineColor
    rw [bitParity_and_xor_right]
    cases bitParity ϱ (φ.1 &&& i) <;> cases bitParity ϱ (φ.1 &&& i') <;> cases b₀ <;> norm_num
  rw [Fintype.sum_prod_type]
  simp_rw [hprod]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, ← Finset.mul_sum]
  have hd0 : i ^^^ i' ≠ 0 := fun h => hne (nat_xor_eq_zero.mp h)
  have hd_lt : i ^^^ i' < 2 ^ ϱ := Nat.xor_lt_two_pow hi hi'
  have hcard := card_bitParity_false ϱ hd0 hd_lt
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one, mul_neg_one]
  have hneg : (Finset.univ.filter fun x : Fin (2 ^ ϱ) => ¬bitParity ϱ (x.1 &&& (i ^^^ i')) = false) =
      Finset.univ.filter fun x : Fin (2 ^ ϱ) => bitParity ϱ (x.1 &&& (i ^^^ i')) = true := by
    ext x; simp
  rw [hneg, hcard.1, hcard.2]
  ring

/-- Second-moment (variance) bound for the thick--thin wire gap `TK_c - TN_c`:
for any nonnegative weights `w : Fin (2^ϱ) → ℝ` bounded by `B`,
`𝔼_{φ, b₀}[(∑ i, s(i) w(i))^2] = ∑ i, w(i)^2 ≤ B * ∑ i, w(i)`. -/
private lemma avg_sq_affineGap (ϱ : ℕ) (hϱ : 1 ≤ ϱ) (w : Fin (2 ^ ϱ) → ℝ) :
    (∑ p : Fin (2 ^ ϱ) × Bool,
      (∑ i : Fin (2 ^ ϱ), affineSign ϱ p.1.1 p.2 i.1 * w i) ^ 2) /
      ((2 * 2 ^ ϱ : ℕ) : ℝ) =
      ∑ i : Fin (2 ^ ϱ), (w i) ^ 2 := by
  have hden_ne : ((2 * 2 ^ ϱ : ℕ) : ℝ) ≠ 0 := by positivity
  have hexp :
      ∑ p : Fin (2 ^ ϱ) × Bool,
        (∑ i : Fin (2 ^ ϱ), affineSign ϱ p.1.1 p.2 i.1 * w i) ^ 2 =
      ∑ i : Fin (2 ^ ϱ), ∑ j : Fin (2 ^ ϱ),
        (w i * w j) *
          ∑ p : Fin (2 ^ ϱ) × Bool, affineSign ϱ p.1.1 p.2 i.1 * affineSign ϱ p.1.1 p.2 j.1 := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hexp]
  have hdiag : ∀ i : Fin (2 ^ ϱ),
      ∑ j : Fin (2 ^ ϱ),
        (w i * w j) *
          ∑ p : Fin (2 ^ ϱ) × Bool, affineSign ϱ p.1.1 p.2 i.1 * affineSign ϱ p.1.1 p.2 j.1 =
      ((2 * 2 ^ ϱ : ℕ) : ℝ) * (w i) ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · have hsq : ∀ p : Fin (2 ^ ϱ) × Bool,
          affineSign ϱ p.1.1 p.2 i.1 * affineSign ϱ p.1.1 p.2 i.1 = 1 := by
        intro p; unfold affineSign; split_ifs <;> norm_num
      simp_rw [hsq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, mul_one]
      push_cast; ring
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
      rw [sum_affineSign_mul_ne ϱ hϱ i.2 j.2 hne, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hdiag, ← Finset.mul_sum]
  field_simp [hden_ne]

/-- Straight thick--thick probability: for any `i < 2^ϱ` and shift `τ < 2^ϱ`,
at least `1/4` of `(φ, b₀)` make `⟨φ, τ⟩ = false` (straight) AND `affineColor φ b₀ i = true` (thick). -/
private lemma prob_straight_thick (ϱ : ℕ) (hϱ : 1 ≤ ϱ) {i τ : ℕ}
    (_hi : i < 2 ^ ϱ) (hτ : τ < 2 ^ ϱ) :
    (1 / 4 : ℝ) ≤
      ((Finset.univ.filter fun p : Fin (2 ^ ϱ) × Bool =>
        bitParity ϱ (p.1.1 &&& τ) = false ∧ affineColor ϱ p.1.1 p.2 i = true).card : ℝ) /
        ((2 * 2 ^ ϱ : ℕ) : ℝ) := by
  have hden_pos : (0 : ℝ) < ((2 * 2 ^ ϱ : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hden_pos]
  -- For every fixed `φ` with `⟨φ, τ⟩ = false`, exactly ONE of `b₀ ∈ {false, true}` gives thick `i`!
  have hcnt :
      (Finset.univ.filter fun p : Fin (2 ^ ϱ) × Bool =>
        bitParity ϱ (p.1.1 &&& τ) = false ∧ affineColor ϱ p.1.1 p.2 i = true).card =
      (Finset.univ.filter fun φ : Fin (2 ^ ϱ) => bitParity ϱ (φ.1 &&& τ) = false).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
    · intro p₁ hp₁ p₂ hp₂ hφ
      have hc1 := (Finset.mem_filter.mp hp₁).2.2
      have hc2 := (Finset.mem_filter.mp hp₂).2.2
      have hb : p₁.2 = p₂.2 := by
        unfold affineColor at hc1 hc2
        rw [hφ] at hc1
        cases hpar : bitParity ϱ (p₂.1.1 &&& i) <;> cases hb1 : p₁.2 <;> cases hb2 : p₂.2 <;>
          simp [hpar, hb1, hb2] at hc1 hc2 ⊢
      exact Prod.ext hφ hb
    · intro φ hφ
      have hst := (Finset.mem_filter.mp hφ).2
      refine ⟨(φ, !(bitParity ϱ (φ.1 &&& i))), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, ?_⟩
      unfold affineColor
      cases bitParity ϱ (φ.1 &&& i) <;> rfl
  rw [hcnt]
  by_cases hτ0 : τ = 0
  · subst hτ0
    have hall : ∀ φ : Fin (2 ^ ϱ), bitParity ϱ (φ.1 &&& 0) = false := by
      intro φ; rw [Nat.and_zero, bitParity_zero]
    have hcard : (Finset.univ.filter fun φ : Fin (2 ^ ϱ) => bitParity ϱ (φ.1 &&& 0) = false).card =
        2 ^ ϱ := by
      rw [Finset.filter_true_of_mem (fun φ _ => hall φ), Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    push_cast
    have : (0 : ℝ) ≤ (2 ^ ϱ : ℝ) := by positivity
    linarith
  · rw [(card_bitParity_false ϱ hτ0 hτ).1]
    have h2 : 2 ∣ 2 ^ ϱ := by
      have : ϱ = (ϱ - 1) + 1 := by omega
      rw [this, pow_succ']; exact dvd_mul_right 2 _
    have hdiv : ((2 ^ ϱ / 2 : ℕ) : ℝ) * 2 = (2 ^ ϱ : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel h2
    push_cast
    linarith

/-! # Section 2: Explicit dual-Fourier mixing theorem, colony marking, and Birkhoff–von Neumann -/

/-! ## 2.1 Walsh–Fourier analysis on `Fin (2 ^ μ)` and mixing of `mixTheta` -/

private def walshNat (μ a x : ℕ) : ℝ :=
  if bitParity μ (a &&& x) then -1 else 1

private lemma walshNat_zero_left (μ x : ℕ) : walshNat μ 0 x = 1 := by
  simp [walshNat, bitParity_zero]

private lemma walshNat_xor_right (μ a x y : ℕ) :
    walshNat μ a (x ^^^ y) = walshNat μ a x * walshNat μ a y := by
  unfold walshNat
  rw [bitParity_and_xor_right]
  cases bitParity μ (a &&& x) <;> cases bitParity μ (a &&& y) <;> norm_num

private lemma walshNat_xor_left (μ a b x : ℕ) :
    walshNat μ (a ^^^ b) x = walshNat μ a x * walshNat μ b x := by
  unfold walshNat
  rw [bitParity_and_xor_left]
  cases bitParity μ (a &&& x) <;> cases bitParity μ (b &&& x) <;> norm_num

private lemma walshNat_sq (μ a x : ℕ) : walshNat μ a x * walshNat μ a x = 1 := by
  unfold walshNat; split_ifs <;> norm_num

private lemma sum_walshNat_right (μ : ℕ) (a : Fin (2 ^ μ)) :
    ∑ x : Fin (2 ^ μ), walshNat μ a.1 x.1 = if a.1 = 0 then (2 ^ μ : ℝ) else 0 := by
  by_cases ha0 : a.1 = 0
  · rw [if_pos ha0, ha0]
    simp [walshNat_zero_left]
  · rw [if_neg ha0]
    have hcard := card_bitParity_false μ ha0 a.2
    have hpar_comm : ∀ x : Fin (2 ^ μ), bitParity μ (a.1 &&& x.1) = bitParity μ (x.1 &&& a.1) := by
      intro x; rw [Nat.and_comm]
    unfold walshNat
    simp_rw [hpar_comm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_neg_one, mul_one]
    have hnot : (Finset.univ.filter fun x : Fin (2 ^ μ) => ¬bitParity μ (x.1 &&& a.1) = true) =
        Finset.univ.filter fun x : Fin (2 ^ μ) => bitParity μ (x.1 &&& a.1) = false := by
      ext x; simp
    rw [hnot, hcard.1, hcard.2]; ring

/-- High-`k` Walsh orthogonality: summing `walshNat μ (c <<< (μ - k)) (x ^^^ y)` over `c < 2^k`
equals `2^k` if `x >>> (μ - k) = y >>> (μ - k)` and `0` otherwise. -/
private lemma sum_walshNat_high {μ k : ℕ} (hk : k ≤ μ) (x y : Fin (2 ^ μ)) :
    ∑ c : Fin (2 ^ k), walshNat μ (c.1 <<< (μ - k)) (x.1 ^^^ y.1) =
      if x.1 >>> (μ - k) = y.1 >>> (μ - k) then (2 ^ k : ℝ) else 0 := by
  have hshift_par : ∀ c : Fin (2 ^ k),
      bitParity μ ((c.1 <<< (μ - k)) &&& (x.1 ^^^ y.1)) =
        bitParity k (c.1 &&& ((x.1 ^^^ y.1) >>> (μ - k))) := by
    intro c
    have h1 : ∀ (n : ℕ), n ≤ k →
        bitParity ((μ - k) + n) ((c.1 <<< (μ - k)) &&& (x.1 ^^^ y.1)) =
          bitParity n (c.1 &&& ((x.1 ^^^ y.1) >>> (μ - k))) := by
      intro n hn
      induction n with
      | zero =>
        simp only [Nat.add_zero, bitParity]
        have hzero : ∀ m : ℕ, m ≤ μ - k →
            bitParity m ((c.1 <<< (μ - k)) &&& (x.1 ^^^ y.1)) = false := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [bitParity, ihm (by omega), Nat.testBit_and, Nat.testBit_shiftLeft]
            simp [show ¬ μ - k ≤ m by omega]
        exact hzero (μ - k) le_rfl
      | succ n ihn =>
        rw [← Nat.add_assoc, bitParity, ihn (by omega), bitParity, Nat.testBit_and,
          Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
        have hge : μ - k ≤ μ - k + n := by omega
        have hsub : μ - k + n - (μ - k) = n := by omega
        simp [Nat.add_comm]
    have hμ : μ - k + k = μ := Nat.sub_add_cancel hk
    simpa [hμ] using h1 k le_rfl
  have hxy_lt : (x.1 ^^^ y.1) >>> (μ - k) < 2 ^ k := by
    rw [Nat.shiftRight_eq_div_pow]
    have hxor_lt : x.1 ^^^ y.1 < 2 ^ (μ - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
      exact Nat.xor_lt_two_pow x.2 y.2
    exact Nat.div_lt_of_lt_mul (by linarith)
  have heq_sum :
      ∑ c : Fin (2 ^ k), walshNat μ (c.1 <<< (μ - k)) (x.1 ^^^ y.1) =
        ∑ c : Fin (2 ^ k), walshNat k ((x.1 ^^^ y.1) >>> (μ - k)) c.1 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold walshNat
    rw [hshift_par c, Nat.and_comm]
  rw [heq_sum, sum_walshNat_right k ⟨(x.1 ^^^ y.1) >>> (μ - k), hxy_lt⟩]
  simp only [Nat.shiftRight_xor_distrib, nat_xor_eq_zero]

private def gHatNat (μ : ℕ) (g : Fin (2 ^ μ) → ℝ) (b : Fin (2 ^ μ)) : ℝ :=
  ∑ x : Fin (2 ^ μ), g x * walshNat μ b.1 x.1

private lemma parsevalNat (μ : ℕ) (g : Fin (2 ^ μ) → ℝ) :
    ∑ b : Fin (2 ^ μ), (gHatNat μ g b) ^ 2 = (2 ^ μ : ℝ) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 := by
  have hexp :
      ∑ b : Fin (2 ^ μ), (gHatNat μ g b) ^ 2 =
        ∑ x : Fin (2 ^ μ), ∑ y : Fin (2 ^ μ),
          g x * g y * ∑ b : Fin (2 ^ μ), walshNat μ b.1 (x.1 ^^^ y.1) := by
    unfold gHatNat
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [walshNat_xor_right]; ring
  rw [hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp only [Nat.xor_self, walshNat, Nat.and_zero, bitParity_zero, Bool.false_eq_true,
      ite_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    ring
  · intro y _ hyx
    have hxy_lt : x.1 ^^^ y.1 < 2 ^ μ := Nat.xor_lt_two_pow x.2 y.2
    have hcomm : ∑ b : Fin (2 ^ μ), walshNat μ b.1 (x.1 ^^^ y.1) =
        ∑ b : Fin (2 ^ μ), walshNat μ (x.1 ^^^ y.1) b.1 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [walshNat, Nat.and_comm]
    rw [hcomm, sum_walshNat_right μ ⟨x.1 ^^^ y.1, hxy_lt⟩]
    have hne : x.1 ^^^ y.1 ≠ 0 := fun h => hyx (Fin.ext (nat_xor_eq_zero.mp h).symm)
    rw [if_neg hne, mul_zero]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Abstract Poisson summation on `Fin (2^μ)` for any dual pair `(M, Θ)` of bijections
satisfying `⟨M b, Θ x⟩ = ⟨b, x⟩` mod 2. -/
private lemma dual_poisson_Vk_Uk {μ k : ℕ} (hk : k ≤ μ)
    (M Θ : Equiv.Perm (Fin (2 ^ μ)))
    (hdual : ∀ b x : Fin (2 ^ μ),
      bitParity μ ((M b).1 &&& (Θ x).1) = bitParity μ (b.1 &&& x.1))
    (g : Fin (2 ^ μ) → ℝ) :
    let S : Fin (2 ^ k) → ℝ := fun c =>
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (Θ x).1 >>> (μ - k) = c.1), g x
    let Sbar : ℝ := (∑ x : Fin (2 ^ μ), g x) / (2 ^ k : ℝ)
    let Vk : ℝ := ∑ c : Fin (2 ^ k), (S c - Sbar) ^ 2
    let Uk : ℝ := (∑ c : Fin (2 ^ k), (S c) ^ 2) - ∑ x : Fin (2 ^ μ), (g x) ^ 2
    Vk = (2 ^ k : ℝ)⁻¹ *
      ∑ b ∈ Finset.univ.filter (fun b : Fin (2 ^ μ) => b.1 ≠ 0 ∧ (M b).1 % 2 ^ (μ - k) = 0),
        (gHatNat μ g b) ^ 2 ∧
    Uk = (2 ^ k : ℝ)⁻¹ * (∑ x : Fin (2 ^ μ), g x) ^ 2 + Vk - ∑ x : Fin (2 ^ μ), (g x) ^ 2 := by
  intro S Sbar Vk Uk
  have h2k_ne : (2 ^ k : ℝ) ≠ 0 := by positivity
  have hS_tot : ∑ c : Fin (2 ^ k), S c = ∑ x : Fin (2 ^ μ), g x := by
    have hmap : ∀ x : Fin (2 ^ μ), (Θ x).1 >>> (μ - k) < 2 ^ k := fun x => by
      rw [Nat.shiftRight_eq_div_pow]
      have h1 : (Θ x).1 < 2 ^ (μ - k) * 2 ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk]; exact (Θ x).2
      exact Nat.div_lt_of_lt_mul (by linarith)
    have := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin (2 ^ μ))))
      (t := (Finset.univ : Finset (Fin (2 ^ k))))
      (g := fun x => (⟨(Θ x).1 >>> (μ - k), hmap x⟩ : Fin (2 ^ k)))
      (f := g)
      (fun _ _ => Finset.mem_univ _)
    rw [← this]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x; simp [Fin.ext_iff]
  have hVk_expand : Vk = (∑ c : Fin (2 ^ k), (S c) ^ 2) - (2 ^ k : ℝ)⁻¹ * (∑ x, g x) ^ 2 := by
    calc
      Vk = ∑ c : Fin (2 ^ k), ((S c) ^ 2 - 2 * Sbar * S c + Sbar ^ 2) :=
            Finset.sum_congr rfl fun c _ => by ring
      _ = (∑ c : Fin (2 ^ k), (S c) ^ 2) - 2 * Sbar * (∑ c, S c) +
            (2 ^ k : ℝ) * Sbar ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
              Nat.cast_ofNat]
      _ = (∑ c : Fin (2 ^ k), (S c) ^ 2) - (2 ^ k : ℝ)⁻¹ * (∑ x, g x) ^ 2 := by
            rw [hS_tot]; dsimp only [Sbar]; field_simp [h2k_ne]; ring
  -- Expand `∑ c, (S c)^2` via high-`k` Walsh orthogonality
  have hS_sq :
      ∑ c : Fin (2 ^ k), (S c) ^ 2 =
        (2 ^ k : ℝ)⁻¹ *
          ∑ b ∈ Finset.univ.filter (fun b : Fin (2 ^ μ) => (M b).1 % 2 ^ (μ - k) = 0),
            (gHatNat μ g b) ^ 2 := by
    have h1 :
        ∑ c : Fin (2 ^ k), (S c) ^ 2 =
          ∑ x : Fin (2 ^ μ), ∑ y : Fin (2 ^ μ),
            if (Θ x).1 >>> (μ - k) = (Θ y).1 >>> (μ - k) then g x * g y else 0 := by
      have hsame_c : ∀ x y : Fin (2 ^ μ),
          (∑ c : Fin (2 ^ k),
            if (Θ x).1 >>> (μ - k) = c.1 ∧ (Θ y).1 >>> (μ - k) = c.1 then g x * g y else 0) =
          if (Θ x).1 >>> (μ - k) = (Θ y).1 >>> (μ - k) then g x * g y else 0 := by
        intro x y
        have hx_lt : (Θ x).1 >>> (μ - k) < 2 ^ k := by
          rw [Nat.shiftRight_eq_div_pow]
          have hlt : (Θ x).1 < 2 ^ (μ - k) * 2 ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hk]; exact (Θ x).2
          exact Nat.div_lt_of_lt_mul (by linarith)
        rw [Finset.sum_eq_single (⟨(Θ x).1 >>> (μ - k), hx_lt⟩ : Fin (2 ^ k))]
        · simp [eq_comm]
        · intro c _ hc
          have hne : (Θ x).1 >>> (μ - k) ≠ c.1 := fun h => hc (Fin.ext h.symm)
          simp [hne]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      have hLHS : ∑ c : Fin (2 ^ k), (S c) ^ 2 =
          ∑ c : Fin (2 ^ k), ∑ x : Fin (2 ^ μ), ∑ y : Fin (2 ^ μ),
            if (Θ x).1 >>> (μ - k) = c.1 ∧ (Θ y).1 >>> (μ - k) = c.1 then g x * g y else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp only [S]
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : (Θ x).1 >>> (μ - k) = c.1
        · simp [hx]
        · simp [hx]
      rw [hLHS, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => hsame_c x y
    rw [h1]
    have h2 :
        ∑ x : Fin (2 ^ μ), ∑ y : Fin (2 ^ μ),
          (if (Θ x).1 >>> (μ - k) = (Θ y).1 >>> (μ - k) then g x * g y else 0) =
        (2 ^ k : ℝ)⁻¹ *
          ∑ c : Fin (2 ^ k),
            (∑ x : Fin (2 ^ μ), g x * walshNat μ (c.1 <<< (μ - k)) (Θ x).1) ^ 2 := by
      have hterm : ∀ x y : Fin (2 ^ μ),
          (if (Θ x).1 >>> (μ - k) = (Θ y).1 >>> (μ - k) then g x * g y else 0) =
            (2 ^ k : ℝ)⁻¹ * ∑ c : Fin (2 ^ k),
              (g x * walshNat μ (c.1 <<< (μ - k)) (Θ x).1) *
              (g y * walshNat μ (c.1 <<< (μ - k)) (Θ y).1) := by
        intro x y
        have hmul :
            ∑ c : Fin (2 ^ k),
              (g x * walshNat μ (c.1 <<< (μ - k)) (Θ x).1) *
              (g y * walshNat μ (c.1 <<< (μ - k)) (Θ y).1) =
            (g x * g y) * ∑ c : Fin (2 ^ k), walshNat μ (c.1 <<< (μ - k)) ((Θ x).1 ^^^ (Θ y).1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [walshNat_xor_right]; ring
        rw [hmul, sum_walshNat_high hk (Θ x) (Θ y)]
        split_ifs
        · field_simp [h2k_ne]
        · ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have hswap1 :
          ∑ x : Fin (2 ^ μ), ∑ y : Fin (2 ^ μ), ∑ c : Fin (2 ^ k),
              (g x * walshNat μ (c.1 <<< (μ - k)) (Θ x).1) *
              (g y * walshNat μ (c.1 <<< (μ - k)) (Θ y).1) =
          ∑ x : Fin (2 ^ μ), ∑ c : Fin (2 ^ k), ∑ y : Fin (2 ^ μ),
              (g x * walshNat μ (c.1 <<< (μ - k)) (Θ x).1) *
              (g y * walshNat μ (c.1 <<< (μ - k)) (Θ y).1) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
    rw [h2]
    congr 1
    -- Biject `c : Fin (2^k)` with `b = M⁻¹ (c <<< (μ - k))`
    refine Finset.sum_bij'
      (fun c _ => M.symm ⟨c.1 <<< (μ - k), by
        rw [Nat.shiftLeft_eq]
        have h1 : c.1 * 2 ^ (μ - k) < 2 ^ k * 2 ^ (μ - k) :=
          Nat.mul_lt_mul_of_pos_right c.2 (by positivity)
        simpa [← pow_add, Nat.add_sub_of_le hk] using h1⟩)
      (fun b _ => ⟨(M b).1 >>> (μ - k), by
        rw [Nat.shiftRight_eq_div_pow]
        have h1 : (M b).1 < 2 ^ (μ - k) * 2 ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hk]; exact (M b).2
        exact Nat.div_lt_of_lt_mul (by linarith)⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro c _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Equiv.apply_symm_apply, Nat.shiftLeft_eq, Nat.mul_mod_left]
    · intro _ _; exact Finset.mem_univ _
    · intro c _
      ext
      simp only [Equiv.apply_symm_apply, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      exact Nat.mul_div_cancel c.1 (by positivity)
    · intro b hb
      have hmod : (M b).1 % 2 ^ (μ - k) = 0 := (Finset.mem_filter.mp hb).2
      apply M.injective
      ext
      simp only [Equiv.apply_symm_apply, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      have hdiv := Nat.div_add_mod (M b).1 (2 ^ (μ - k))
      rw [hmod, add_zero, mul_comm] at hdiv
      exact hdiv
    · intro c _
      dsimp only [gHatNat]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      unfold walshNat
      have hpar := hdual (M.symm ⟨c.1 <<< (μ - k), by
          rw [Nat.shiftLeft_eq]
          have h1 : c.1 * 2 ^ (μ - k) < 2 ^ k * 2 ^ (μ - k) :=
            Nat.mul_lt_mul_of_pos_right c.2 (by positivity)
          simpa [← pow_add, Nat.add_sub_of_le hk] using h1⟩) x
      simp only [Equiv.apply_symm_apply] at hpar
      rw [hpar]
  have hzero_term :
      ∑ b ∈ Finset.univ.filter (fun b : Fin (2 ^ μ) => (M b).1 % 2 ^ (μ - k) = 0),
        (gHatNat μ g b) ^ 2 =
      (∑ x : Fin (2 ^ μ), g x) ^ 2 +
        ∑ b ∈ Finset.univ.filter (fun b : Fin (2 ^ μ) => b.1 ≠ 0 ∧ (M b).1 % 2 ^ (μ - k) = 0),
          (gHatNat μ g b) ^ 2 := by
    have hM0 : (M ⟨0, by positivity⟩).1 = 0 := by
      have h0 : ∀ x : Fin (2 ^ μ), bitParity μ ((M ⟨0, by positivity⟩).1 &&& x.1) = false := by
        intro x
        have := hdual ⟨0, by positivity⟩ (Θ.symm x)
        simp only [Equiv.apply_symm_apply, Nat.zero_and, bitParity_zero] at this
        exact this
      by_contra hne
      have hcard := card_bitParity_false μ hne (M ⟨0, by positivity⟩).2
      have h1 : (Finset.univ.filter fun x : Fin (2 ^ μ) =>
          bitParity μ (x.1 &&& (M ⟨0, by positivity⟩).1) = true).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _
        rw [Nat.and_comm, h0 x]; decide
      rw [h1] at hcard
      have h2ge : 2 ≤ 2 ^ μ := by
        by_cases hμ0 : μ = 0
        · subst hμ0; exfalso; have := (M ⟨0, by positivity⟩).2; omega
        · exact Nat.le_self_pow hμ0 2
      omega
    have hmem0 : (⟨0, by positivity⟩ : Fin (2 ^ μ)) ∈
        Finset.univ.filter (fun b : Fin (2 ^ μ) => (M b).1 % 2 ^ (μ - k) = 0) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hM0, Nat.zero_mod]
    rw [← Finset.add_sum_erase _ _ hmem0]
    congr 1
    · unfold gHatNat; simp [walshNat_zero_left]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext b
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        Fin.ext_iff]
  constructor
  · rw [hVk_expand, hS_sq, hzero_term]; ring
  · dsimp only [Uk]; linarith only [hVk_expand]

/-- Duality and XOR-linearity of the explicit mixing pair `(mixFwd, mixTheta)`! -/
private lemma mixFwd_xor (μ ρ' L u α : ℕ) (hρ' : 1 ≤ ρ')
    (b₁ b₂ : ℕ) :
    mixFwd μ ρ' (firstIrredPoly ρ' hρ') L u α (b₁ ^^^ b₂) =
      mixFwd μ ρ' (firstIrredPoly ρ' hρ') L u α b₁ ^^^
        mixFwd μ ρ' (firstIrredPoly ρ' hρ') L u α b₂ := by
  set P := firstIrredPoly ρ' hρ'
  unfold mixFwd
  dsimp only
  have hfold : ∀ (n : ℕ) (acc₁ acc₂ : ℕ),
      (List.range n).foldl
        (fun acc m => acc ^^^ polyMulModBits P (polyPowModBits P α m) (((b₁ ^^^ b₂) >>> (m * ρ')) % 2 ^ ρ'))
        (acc₁ ^^^ acc₂) =
      (List.range n).foldl
        (fun acc m => acc ^^^ polyMulModBits P (polyPowModBits P α m) ((b₁ >>> (m * ρ')) % 2 ^ ρ')) acc₁ ^^^
      (List.range n).foldl
        (fun acc m => acc ^^^ polyMulModBits P (polyPowModBits P α m) ((b₂ >>> (m * ρ')) % 2 ^ ρ')) acc₂ := by
    intro n
    induction n with
    | zero => intro acc₁ acc₂; rfl
    | succ n ih =>
      intro acc₁ acc₂
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih]
      have hchunk : ((b₁ ^^^ b₂) >>> (n * ρ')) % 2 ^ ρ' =
          ((b₁ >>> (n * ρ')) % 2 ^ ρ') ^^^ ((b₂ >>> (n * ρ')) % 2 ^ ρ') := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
        by_cases hi : i < ρ' <;> simp [hi]
      rw [hchunk, show P = firstIrredPoly ρ' hρ' from rfl, polyMulModBits_xor_right ρ' hρ']
      ac_rfl
  have hsum := hfold L 0 0
  rw [Nat.xor_zero] at hsum
  rw [hsum, show P = firstIrredPoly ρ' hρ' from rfl, polyMulModBits_xor_right ρ' hρ']
  have hsh : ((b₁ ^^^ b₂) >>> ρ') <<< ρ' = ((b₁ >>> ρ') <<< ρ') ^^^ ((b₂ >>> ρ') <<< ρ') := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hi : ρ' ≤ i <;> simp [hi]
  rw [hsh]
  ac_rfl

private lemma mixFwd_lt (μ ρ' L u α b : ℕ) (hρ' : 1 ≤ ρ') (hρ'μ : ρ' ≤ μ) (hb : b < 2 ^ μ) :
    mixFwd μ ρ' (firstIrredPoly ρ' hρ') L u α b < 2 ^ μ := by
  unfold mixFwd
  dsimp only
  apply Nat.xor_lt_two_pow
  · rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have h1 : b / 2 ^ ρ' * 2 ^ ρ' ≤ b := Nat.div_mul_le_self b (2 ^ ρ')
    omega
  · exact lt_of_lt_of_le (polyMulModBits_lt ρ' hρ' _ _) (Nat.pow_le_pow_right (by omega) hρ'μ)

private lemma mixTheta_lt (μ ρ' P L v α x : ℕ) :
    mixTheta μ ρ' P L v α x < 2 ^ μ :=
  Nat.mod_lt _ (by positivity)

private lemma mixTheta_xor (μ ρ' P L v α x₁ x₂ : ℕ) :
    mixTheta μ ρ' P L v α (x₁ ^^^ x₂) =
      mixTheta μ ρ' P L v α x₁ ^^^ mixTheta μ ρ' P L v α x₂ := by
  unfold mixTheta
  dsimp only
  have hx0 : (x₁ ^^^ x₂) % 2 ^ ρ' = (x₁ % 2 ^ ρ') ^^^ (x₂ % 2 ^ ρ') := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow]
    by_cases hi : i < ρ' <;> simp [hi]
  have hsh : ((x₁ ^^^ x₂) >>> ρ') <<< ρ' = ((x₁ >>> ρ') <<< ρ') ^^^ ((x₂ >>> ρ') <<< ρ') := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hi : ρ' ≤ i <;> simp [hi]
  have hfold : ∀ (n : ℕ) (acc₁ acc₂ : ℕ),
      (List.range n).foldl
        (fun acc m' =>
          acc ^^^ (polyMulTransBits ρ' P (polyPowModBits P α (m' + 1)) ((x₁ % 2 ^ ρ') ^^^ (x₂ % 2 ^ ρ')) <<<
            ((m' + 1) * ρ')))
        (acc₁ ^^^ acc₂) =
      (List.range n).foldl
        (fun acc m' =>
          acc ^^^ (polyMulTransBits ρ' P (polyPowModBits P α (m' + 1)) (x₁ % 2 ^ ρ') <<< ((m' + 1) * ρ'))) acc₁ ^^^
      (List.range n).foldl
        (fun acc m' =>
          acc ^^^ (polyMulTransBits ρ' P (polyPowModBits P α (m' + 1)) (x₂ % 2 ^ ρ') <<< ((m' + 1) * ρ'))) acc₂ := by
    intro n
    induction n with
    | zero => intro acc₁ acc₂; rfl
    | succ n ih =>
      intro acc₁ acc₂
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih, polyMulTransBits_xor]
      have hsh' : ∀ a b k : ℕ, (a ^^^ b) <<< k = (a <<< k) ^^^ (b <<< k) := by
        intro a b k; apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_xor, Nat.testBit_shiftLeft]
        by_cases hi : k ≤ i <;> simp [hi]
      rw [hsh']
      ac_rfl
  rw [hx0, hsh, hfold (L - 1), polyMulTransBits_xor]
  have hmod_xor : ∀ a b : ℕ, (a ^^^ b) % 2 ^ μ = (a % 2 ^ μ) ^^^ (b % 2 ^ μ) := by
    intro a b; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow]
    by_cases hi : i < μ <;> simp [hi]
  have hrearr :
      ((List.range (L - 1)).foldl
          (fun acc m' => acc ^^^ (polyMulTransBits ρ' P (polyPowModBits P α (m' + 1)) (x₁ % 2 ^ ρ') <<< ((m' + 1) * ρ')))
          ((x₁ >>> ρ') <<< ρ') ^^^
        (List.range (L - 1)).foldl
          (fun acc m' => acc ^^^ (polyMulTransBits ρ' P (polyPowModBits P α (m' + 1)) (x₂ % 2 ^ ρ') <<< ((m' + 1) * ρ')))
          ((x₂ >>> ρ') <<< ρ')) ^^^
        (polyMulTransBits ρ' P v (x₁ % 2 ^ ρ') ^^^ polyMulTransBits ρ' P v (x₂ % 2 ^ ρ')) =
      ((List.range (L - 1)).foldl
          (fun acc m' => acc ^^^ (polyMulTransBits ρ' P (polyPowModBits P α (m' + 1)) (x₁ % 2 ^ ρ') <<< ((m' + 1) * ρ')))
          ((x₁ >>> ρ') <<< ρ') ^^^ polyMulTransBits ρ' P v (x₁ % 2 ^ ρ')) ^^^
      ((List.range (L - 1)).foldl
          (fun acc m' => acc ^^^ (polyMulTransBits ρ' P (polyPowModBits P α (m' + 1)) (x₂ % 2 ^ ρ') <<< ((m' + 1) * ρ')))
          ((x₂ >>> ρ') <<< ρ') ^^^ polyMulTransBits ρ' P v (x₂ % 2 ^ ρ')) := by ac_rfl
  rw [hrearr]
  exact hmod_xor _ _

/-- Key duality identity: when `u * v ≡ 1 (mod P)` and `μ ≤ L * ρ'`, `ρ' ≤ μ`,
`bitParity μ (mixFwd b &&& mixTheta x) = bitParity μ (b &&& x)` for all `b, x < 2 ^ μ`. -/
private lemma mixFwd_mixTheta_dual {μ ρ' L u v α : ℕ} (hρ' : 1 ≤ ρ') (hρ'μ : ρ' ≤ μ)
    (hL : 1 ≤ L) (_hμL : μ ≤ L * ρ')
    (huv : polyMulModBits (firstIrredPoly ρ' hρ') u v = 1)
    {b x : ℕ} (hb : b < 2 ^ μ) (_hx : x < 2 ^ μ) :
    bitParity μ (mixFwd μ ρ' (firstIrredPoly ρ' hρ') L u α b &&&
        mixTheta μ ρ' (firstIrredPoly ρ' hρ') L v α x) =
      bitParity μ (b &&& x) := by
  set P := firstIrredPoly ρ' hρ'
  have hlow_split : ∀ a c : ℕ,
      bitParity μ (a &&& c) =
        xor (bitParity ρ' ((a % 2 ^ ρ') &&& (c % 2 ^ ρ')))
            (bitParity (μ - ρ') ((a >>> ρ') &&& (c >>> ρ'))) := by
    intro a c
    have h1 : ∀ n : ℕ, bitParity (ρ' + n) (a &&& c) =
        xor (bitParity ρ' ((a % 2 ^ ρ') &&& (c % 2 ^ ρ')))
            (bitParity n ((a >>> ρ') &&& (c >>> ρ'))) := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.add_zero, bitParity, Bool.xor_false]
        have hlo : ∀ m : ℕ, m ≤ ρ' → bitParity m (a &&& c) = bitParity m ((a % 2 ^ ρ') &&& (c % 2 ^ ρ')) := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [bitParity, bitParity, ihm (by omega), Nat.testBit_and, Nat.testBit_and,
              Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
            simp [show m < ρ' by omega]
        exact hlo ρ' le_rfl
      | succ n ihn =>
        rw [← Nat.add_assoc, bitParity, ihn, bitParity, Bool.xor_assoc]
        congr 1
        simp only [Nat.testBit_and, Nat.testBit_shiftRight]
    simpa [Nat.add_sub_of_le hρ'μ] using h1 (μ - ρ')
  -- Helper: parity of shifted chunk `b &&& (mask <<< (m * ρ'))` equals `bitParity ρ' (b_m &&& mask)`
  have hchunk_par : ∀ (m : ℕ) (mask : ℕ), 1 ≤ m → mask < 2 ^ ρ' →
      bitParity μ (b &&& ((mask <<< (m * ρ')) % 2 ^ μ)) =
        bitParity ρ' (((b >>> (m * ρ')) % 2 ^ ρ') &&& mask) := by
    intro m mask _ hmask
    have h1 : ∀ k : ℕ, bitParity k (b &&& ((mask <<< (m * ρ')) % 2 ^ μ)) =
        if k ≤ m * ρ' then false
        else bitParity (min (k - m * ρ') (min ρ' (μ - m * ρ'))) (((b >>> (m * ρ')) % 2 ^ ρ') &&& mask) := by
      intro k
      induction k with
      | zero => simp [bitParity]
      | succ k ihk =>
        rw [bitParity, ihk, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
        by_cases hk1 : k < m * ρ'
        · have hk1' : k + 1 ≤ m * ρ' := by omega
          have hk0 : k ≤ m * ρ' := by omega
          have hns : ¬ m * ρ' ≤ k := by omega
          simp [hk1', hk0, hns]
        · have hk1' : ¬ k + 1 ≤ m * ρ' := by omega
          have hle : m * ρ' ≤ k := by omega
          rw [if_neg hk1']
          by_cases hkeq : k = m * ρ'
          · subst hkeq
            rw [if_pos le_rfl, Bool.false_xor]
            have hsub0 : m * ρ' - m * ρ' = 0 := by omega
            have hsub1 : m * ρ' + 1 - m * ρ' = 1 := by omega
            by_cases hμm : m * ρ' < μ
            · have hmin1 : min 1 (min ρ' (μ - m * ρ')) = 1 := by omega
              rw [hsub1, hmin1]
              simp only [bitParity, Bool.false_xor, Nat.testBit_and, Nat.testBit_mod_two_pow,
                Nat.testBit_shiftRight, hsub0, hμm, hle, decide_true, Bool.true_and, Nat.add_zero]
              simp [show 0 < ρ' by omega]
            · have hmin0 : min 1 (min ρ' (μ - m * ρ')) = 0 := by omega
              rw [hsub1, hmin0]
              simp [bitParity, hμm]
          · have hgt : ¬ k ≤ m * ρ' := by omega
            rw [if_neg hgt]
            by_cases hlt_end : k - m * ρ' < min ρ' (μ - m * ρ')
            · have hkm : k < μ := by omega
              have hmin_eq : min (k + 1 - m * ρ') (min ρ' (μ - m * ρ')) = (k - m * ρ') + 1 := by omega
              have hmin_prev : min (k - m * ρ') (min ρ' (μ - m * ρ')) = k - m * ρ' := by omega
              rw [hmin_eq, hmin_prev, bitParity]
              congr 1
              simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
                hkm, hle, decide_true, Bool.true_and]
              have hsub_lt : k - m * ρ' < ρ' := by omega
              have hadd_eq : m * ρ' + (k - m * ρ') = k := by omega
              simp [hsub_lt, hadd_eq]
            · have hmin_eq : min (k + 1 - m * ρ') (min ρ' (μ - m * ρ')) =
                  min (k - m * ρ') (min ρ' (μ - m * ρ')) := by omega
              rw [hmin_eq]
              have hbit_f : (decide (k < μ) && (decide (m * ρ' ≤ k) && Nat.testBit mask (k - m * ρ'))) = false := by
                by_cases hkm : k < μ
                · have hge_ρ : ρ' ≤ k - m * ρ' := by omega
                  have hf := Nat.testBit_eq_false_of_lt
                    (lt_of_lt_of_le hmask (Nat.pow_le_pow_right (by omega) hge_ρ))
                  simp [hf]
                · simp [hkm]
              simp [hbit_f]
    have hμ_eq := h1 μ
    by_cases hμm : μ ≤ m * ρ'
    · rw [if_pos hμm] at hμ_eq
      rw [hμ_eq]
      have hdiv0 : b >>> (m * ρ') = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hμm))
      simp [hdiv0, bitParity_zero]
    · rw [if_neg hμm] at hμ_eq
      rw [hμ_eq]
      have hmin_le : min (μ - m * ρ') (min ρ' (μ - m * ρ')) = min ρ' (μ - m * ρ') := by omega
      rw [hmin_le]
      -- For `i ≥ μ - m * ρ'`, bit `i` of `b >>> (m * ρ')` is false since `b < 2^μ`
      have htrunc : ∀ n : ℕ, min ρ' (μ - m * ρ') ≤ n →
          bitParity n (((b >>> (m * ρ')) % 2 ^ ρ') &&& mask) =
            bitParity (min ρ' (μ - m * ρ')) (((b >>> (m * ρ')) % 2 ^ ρ') &&& mask) := by
        intro n hn
        induction n with
        | zero =>
          have : min ρ' (μ - m * ρ') = 0 := by omega
          rw [this]
        | succ n ihn =>
          by_cases hle' : min ρ' (μ - m * ρ') ≤ n
          · rw [bitParity, ihn hle', Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
            by_cases hnρ : n < ρ'
            · have hgeμ : μ ≤ m * ρ' + n := by omega
              have hbf := Nat.testBit_eq_false_of_lt
                (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hgeμ))
              simp [hbf]
            · simp [hnρ]
          · have heq' : min ρ' (μ - m * ρ') = n + 1 := by omega
            rw [heq']
      exact (htrunc ρ' (Nat.min_le_left _ _)).symm
  -- Now evaluate `mixFwd b` and `mixTheta x` componentwise!
  set bHi := (b >>> ρ') <<< ρ'
  set sumLow := (List.range L).foldl
    (fun acc m => acc ^^^ polyMulModBits P (polyPowModBits P α m) ((b >>> (m * ρ')) % 2 ^ ρ')) 0
  set fwdLow := polyMulModBits P u sumLow
  set x0 := x % 2 ^ ρ'
  set y0 := polyMulTransBits ρ' P v x0
  set yHiRaw := (List.range (L - 1)).foldl
    (fun acc m' => acc ^^^ (polyMulTransBits ρ' P (polyPowModBits P α (m' + 1)) x0 <<< ((m' + 1) * ρ')))
    ((x >>> ρ') <<< ρ')
  have hfwd_eq : mixFwd μ ρ' P L u α b = bHi ^^^ fwdLow := rfl
  have htheta_eq : mixTheta μ ρ' P L v α x = (yHiRaw ^^^ y0) % 2 ^ μ := rfl
  rw [hfwd_eq, htheta_eq]
  have hmod_par : ∀ a c : ℕ, bitParity μ (a &&& (c % 2 ^ μ)) = bitParity μ (a &&& c) := by
    intro a c
    have h1 : ∀ n : ℕ, n ≤ μ → bitParity n (a &&& (c % 2 ^ μ)) = bitParity n (a &&& c) := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [bitParity, bitParity, ihn (by omega), Nat.testBit_and, Nat.testBit_and,
          Nat.testBit_mod_two_pow]
        simp [show n < μ by omega]
    exact h1 μ le_rfl
  rw [hmod_par, bitParity_and_xor_left, bitParity_and_xor_right, bitParity_and_xor_right]
  -- Cross terms `bHi &&& y0 = 0` and `fwdLow &&& yHiRaw = 0` (disjoint bit ranges `< ρ'` vs `≥ ρ'`)!
  have hdisj_hi_lo : ∀ a c : ℕ, (∀ i < ρ', Nat.testBit a i = false) → c < 2 ^ ρ' →
      bitParity μ (a &&& c) = false := by
    intro a c ha hc
    have h0 : a &&& c = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i < ρ'
      · simp [ha i hi]
      · have hcf := Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega : ρ' ≤ i)))
        simp [hcf]
    rw [h0, bitParity_zero]
  have hbHi_lo : ∀ i < ρ', Nat.testBit bHi i = false := by
    intro i hi; simp [bHi, Nat.testBit_shiftLeft, show ¬ ρ' ≤ i by omega]
  have hyHi_lo : ∀ i < ρ', Nat.testBit yHiRaw i = false := by
    intro i hi
    have hfold_lo : ∀ n : ℕ,
        Nat.testBit ((List.range n).foldl
          (fun acc m' => acc ^^^ (polyMulTransBits ρ' P (polyPowModBits P α (m' + 1)) x0 <<< ((m' + 1) * ρ')))
          ((x >>> ρ') <<< ρ')) i = false := by
      intro n
      induction n with
      | zero => simp [Nat.testBit_shiftLeft, show ¬ ρ' ≤ i by omega]
      | succ n ihn =>
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Nat.testBit_xor, ihn, Bool.false_xor, Nat.testBit_shiftLeft]
        have hnot : ¬ (n + 1) * ρ' ≤ i := by
          have : ρ' ≤ (n + 1) * ρ' := Nat.le_mul_of_pos_left ρ' (by omega)
          omega
        simp [hnot]
    exact hfold_lo (L - 1)
  have hcross1 : bitParity μ (bHi &&& y0) = false :=
    hdisj_hi_lo bHi y0 hbHi_lo (polyMulTransBits_lt ρ' P v x0)
  have hcross2 : bitParity μ (fwdLow &&& yHiRaw) = false := by
    rw [Nat.and_comm]
    exact hdisj_hi_lo yHiRaw fwdLow hyHi_lo (polyMulModBits_lt ρ' hρ' _ _)
  rw [hcross1, hcross2, Bool.xor_false, Bool.false_xor]
  -- Evaluate the low-bit term `bitParity μ (fwdLow &&& y0)`!
  have hpar_low_eq : ∀ a c : ℕ, a < 2 ^ ρ' → c < 2 ^ ρ' →
      bitParity μ (a &&& c) = bitParity ρ' (a &&& c) := by
    intro a c ha hc
    have h1 : ∀ n : ℕ, ρ' ≤ n → bitParity n (a &&& c) = bitParity ρ' (a &&& c) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ihn =>
        by_cases hle' : ρ' ≤ n
        · rw [bitParity, ihn hle', Nat.testBit_and]
          have haf := Nat.testBit_eq_false_of_lt
            (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hle'))
          simp [haf]
        · have heq : n + 1 = ρ' := by omega
          rw [heq]
    exact h1 μ hρ'μ
  have hlow_term : bitParity μ (fwdLow &&& y0) = bitParity ρ' (sumLow &&& x0) := by
    rw [hpar_low_eq fwdLow y0 (polyMulModBits_lt ρ' hρ' _ _) (polyMulTransBits_lt ρ' P v x0)]
    dsimp only [fwdLow, y0]
    rw [show P = firstIrredPoly ρ' hρ' from rfl,
      bitParity_polyMulTransBits ρ' hρ' v _ x0 (polyMulModBits_lt ρ' hρ' _ _),
      ← polyMulModBits_assoc ρ' hρ', polyMulModBits_comm ρ' hρ' v u, huv]
    have hsumLow_lt : sumLow < 2 ^ ρ' := by
      have hfold_lt : ∀ n : ℕ,
          (List.range n).foldl
            (fun acc m => acc ^^^ polyMulModBits P (polyPowModBits P α m) ((b >>> (m * ρ')) % 2 ^ ρ')) 0 < 2 ^ ρ' := by
        intro n; induction n with
        | zero => positivity
        | succ n ihn =>
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact Nat.xor_lt_two_pow ihn (polyMulModBits_lt ρ' hρ' _ _)
      exact hfold_lt L
    have hone : polyMulModBits (firstIrredPoly ρ' hρ') 1 sumLow = sumLow := by
      apply toPolyField_injOn ρ' hρ' (polyMulModBits_lt ρ' hρ' _ _) hsumLow_lt
      rw [toPolyField_polyMulModBits, toPolyField_one, one_mul]
    rw [hone]
  -- Expand `bitParity ρ' (sumLow &&& x0)` over `m = 0 .. L - 1`
  have hsumLow_par :
      bitParity ρ' (sumLow &&& x0) =
        xor (bitParity ρ' ((b % 2 ^ ρ') &&& x0))
          ((List.range (L - 1)).foldl
            (fun acc m' =>
              xor acc (bitParity ρ' (polyMulModBits P (polyPowModBits P α (m' + 1))
                ((b >>> ((m' + 1) * ρ')) % 2 ^ ρ') &&& x0))) false) := by
    have hfold_par : ∀ n : ℕ,
        bitParity ρ' ((List.range (n + 1)).foldl
          (fun acc m => acc ^^^ polyMulModBits P (polyPowModBits P α m) ((b >>> (m * ρ')) % 2 ^ ρ')) 0 &&& x0) =
        xor (bitParity ρ' ((b % 2 ^ ρ') &&& x0))
          ((List.range n).foldl
            (fun acc m' =>
              xor acc (bitParity ρ' (polyMulModBits P (polyPowModBits P α (m' + 1))
                ((b >>> ((m' + 1) * ρ')) % 2 ^ ρ') &&& x0))) false) := by
      intro n
      induction n with
      | zero =>
        change bitParity ρ' ((0 ^^^ polyMulModBits P (polyPowModBits P α 0) ((b >>> (0 * ρ')) % 2 ^ ρ')) &&& x0) =
          xor (bitParity ρ' ((b % 2 ^ ρ') &&& x0)) false
        simp only [Nat.zero_xor, Nat.zero_mul, Nat.shiftRight_zero, polyPowModBits, Bool.xor_false]
        have h1 : polyMulModBits P 1 (b % 2 ^ ρ') = b % 2 ^ ρ' := by
          apply toPolyField_injOn ρ' hρ' (polyMulModBits_lt ρ' hρ' _ _) (Nat.mod_lt _ (by positivity))
          rw [toPolyField_polyMulModBits, toPolyField_one, one_mul]
        rw [h1]
      | succ n ihn =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          bitParity_and_xor_left, ihn, List.range_succ, List.foldl_append, List.foldl_cons,
          List.foldl_nil, Bool.xor_assoc]
    have hL_eq : L = (L - 1) + 1 := by omega
    simpa [sumLow, ← hL_eq] using hfold_par (L - 1)
  -- Evaluate the high-bit term `bitParity μ (bHi &&& yHiRaw)`!
  have hhi_term :
      bitParity μ (bHi &&& yHiRaw) =
        xor (bitParity μ (bHi &&& ((x >>> ρ') <<< ρ')))
          ((List.range (L - 1)).foldl
            (fun acc m' =>
              xor acc (bitParity ρ' (polyMulModBits P (polyPowModBits P α (m' + 1))
                ((b >>> ((m' + 1) * ρ')) % 2 ^ ρ') &&& x0))) false) := by
    have hfold_hi : ∀ n : ℕ,
        bitParity μ (bHi &&& (List.range n).foldl
          (fun acc m' => acc ^^^ (polyMulTransBits ρ' P (polyPowModBits P α (m' + 1)) x0 <<< ((m' + 1) * ρ')))
          ((x >>> ρ') <<< ρ')) =
        xor (bitParity μ (bHi &&& ((x >>> ρ') <<< ρ')))
          ((List.range n).foldl
            (fun acc m' =>
              xor acc (bitParity ρ' (polyMulModBits P (polyPowModBits P α (m' + 1))
                ((b >>> ((m' + 1) * ρ')) % 2 ^ ρ') &&& x0))) false) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [bitParity_and_xor_right, ihn, Bool.xor_assoc]
        congr 1
        -- `bHi` agrees with `b` on all bits `≥ ρ'`, and `... <<< ((n+1)*ρ')` has 0 on bits `< ρ'`!
        have hbHi_eq : bitParity μ (bHi &&& (polyMulTransBits ρ' P (polyPowModBits P α (n + 1)) x0 <<< ((n + 1) * ρ'))) =
            bitParity μ (b &&& ((polyMulTransBits ρ' P (polyPowModBits P α (n + 1)) x0 <<< ((n + 1) * ρ')) % 2 ^ μ)) := by
          rw [hmod_par]
          have h1 : ∀ k : ℕ, bitParity k (bHi &&& (polyMulTransBits ρ' P (polyPowModBits P α (n + 1)) x0 <<< ((n + 1) * ρ'))) =
              bitParity k (b &&& (polyMulTransBits ρ' P (polyPowModBits P α (n + 1)) x0 <<< ((n + 1) * ρ'))) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ihk =>
              rw [bitParity, bitParity, ihk, Nat.testBit_and, Nat.testBit_and]
              by_cases hk : ρ' ≤ k
              · have hbt : Nat.testBit bHi k = Nat.testBit b k := by
                  simp [bHi, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hk, Nat.add_sub_of_le hk]
                rw [hbt]
              · have hsh0 : Nat.testBit (polyMulTransBits ρ' P (polyPowModBits P α (n + 1)) x0 <<< ((n + 1) * ρ')) k = false := by
                  rw [Nat.testBit_shiftLeft]
                  have : ρ' ≤ (n + 1) * ρ' := Nat.le_mul_of_pos_left ρ' (by omega)
                  simp [show ¬ (n + 1) * ρ' ≤ k by omega]
                simp [hsh0]
          exact h1 μ
        rw [hbHi_eq, hchunk_par (n + 1) _ (by omega) (polyMulTransBits_lt ρ' P _ _),
          show P = firstIrredPoly ρ' hρ' from rfl,
          bitParity_polyMulTransBits ρ' hρ' _ _ x0 (Nat.mod_lt _ (by positivity))]
    exact hfold_hi (L - 1)
  rw [hlow_term, hsumLow_par, hhi_term]
  -- The two `foldl` sums cancel in `Bool` (`xor` self = false)!
  have hcancel : ∀ a c s : Bool, xor (xor a s) (xor c s) = xor a c := by
    intro a c s; cases a <;> cases c <;> cases s <;> rfl
  rw [hcancel]
  -- Finally, `bitParity μ (bHi &&& ((x >>> ρ') <<< ρ')) ^^ bitParity ρ' ((b % 2^ρ') &&& x0) = bitParity μ (b &&& x)`!
  rw [hlow_split b x, Bool.xor_comm]
  congr 1
  -- Show `bitParity μ (bHi &&& ((x >>> ρ') <<< ρ')) = bitParity (μ - ρ') ((b >>> ρ') &&& (x >>> ρ'))`
  have h1 : ∀ n : ℕ, bitParity (ρ' + n) (bHi &&& ((x >>> ρ') <<< ρ')) =
      bitParity n ((b >>> ρ') &&& (x >>> ρ')) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.add_zero, bitParity]
      have hlo : ∀ m : ℕ, m ≤ ρ' → bitParity m (bHi &&& ((x >>> ρ') <<< ρ')) = false := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [bitParity, ihm (by omega), Nat.testBit_and, hbHi_lo m (by omega)]
          rfl
      exact hlo ρ' le_rfl
    | succ n ihn =>
      rw [← Nat.add_assoc, bitParity, ihn, bitParity]
      congr 1
      simp only [bHi, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
        show ρ' ≤ ρ' + n by omega, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
  simpa [Nat.add_sub_of_le hρ'μ] using h1 (μ - ρ')

/-- `mixFwd` and `mixTheta` are bijections on `Fin (2 ^ μ)` when `1 ≤ u < 2^ρ'` and `u*v ≡ 1 (mod P)`. -/
private lemma mixFwd_injOn {μ ρ' L u α : ℕ} (hρ' : 1 ≤ ρ') (_hρ'μ : ρ' ≤ μ)
    (hL : 1 ≤ L) (hu1 : 1 ≤ u) (hu2 : u < 2 ^ ρ')
    {b₁ b₂ : ℕ} (hb₁ : b₁ < 2 ^ μ) (hb₂ : b₂ < 2 ^ μ)
    (hEq : mixFwd μ ρ' (firstIrredPoly ρ' hρ') L u α b₁ =
      mixFwd μ ρ' (firstIrredPoly ρ' hρ') L u α b₂) : b₁ = b₂ := by
  set P := firstIrredPoly ρ' hρ'
  have hdiff : mixFwd μ ρ' P L u α (b₁ ^^^ b₂) = 0 := by
    rw [mixFwd_xor μ ρ' L u α hρ', hEq, Nat.xor_self]
  set b := b₁ ^^^ b₂
  have hb_lt : b < 2 ^ μ := Nat.xor_lt_two_pow hb₁ hb₂
  -- High bits `b >>> ρ'` equal `mixFwd b >>> ρ' = 0`!
  have hhi0 : b >>> ρ' = 0 := by
    have h1 := congrArg (fun z => z >>> ρ') hdiff
    unfold mixFwd at h1
    dsimp only at h1
    rw [Nat.shiftRight_xor_distrib, Nat.zero_shiftRight] at h1
    have hlo0 : polyMulModBits P u
        ((List.range L).foldl
          (fun acc m => acc ^^^ polyMulModBits P (polyPowModBits P α m) ((b >>> (m * ρ')) % 2 ^ ρ')) 0) >>> ρ' = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (polyMulModBits_lt ρ' hρ' _ _)
    rw [hlo0, Nat.xor_zero] at h1
    have hsh : ((b >>> ρ') <<< ρ') >>> ρ' = b >>> ρ' := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      exact Nat.mul_div_cancel _ (by positivity)
    rwa [hsh] at h1
  -- So `b < 2 ^ ρ'`, hence all higher chunks `m ≥ 1` are `0`, so `sumLow = b`!
  have hb_lo : b < 2 ^ ρ' := by
    by_contra hge; push Not at hge
    rw [Nat.shiftRight_eq_div_pow] at hhi0
    have := Nat.div_pos hge (by positivity : 0 < 2 ^ ρ')
    omega
  have hsum_eq :
      (List.range L).foldl
        (fun acc m => acc ^^^ polyMulModBits P (polyPowModBits P α m) ((b >>> (m * ρ')) % 2 ^ ρ')) 0 = b := by
    have hstep : ∀ n : ℕ,
        (List.range (n + 1)).foldl
          (fun acc m => acc ^^^ polyMulModBits P (polyPowModBits P α m) ((b >>> (m * ρ')) % 2 ^ ρ')) 0 = b := by
      intro n
      induction n with
      | zero =>
        change 0 ^^^ polyMulModBits P (polyPowModBits P α 0) ((b >>> (0 * ρ')) % 2 ^ ρ') = b
        simp only [Nat.zero_xor, Nat.zero_mul, Nat.shiftRight_zero, polyPowModBits, Nat.mod_eq_of_lt hb_lo]
        apply toPolyField_injOn ρ' hρ' (polyMulModBits_lt ρ' hρ' _ _) hb_lo
        rw [toPolyField_polyMulModBits, toPolyField_one, one_mul]
      | succ n ihn =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihn]
        have hdiv0 : b >>> ((n + 1) * ρ') = 0 := by
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.div_eq_of_lt (lt_of_lt_of_le hb_lo (Nat.pow_le_pow_right (by omega)
            (Nat.le_mul_of_pos_left ρ' (by omega))))
        rw [hdiv0, Nat.zero_mod, show P = firstIrredPoly ρ' hρ' from rfl,
          polyMulModBits_zero_right ρ' hρ', Nat.xor_zero]
    have hL_eq : L = (L - 1) + 1 := by omega
    simpa [← hL_eq] using hstep (L - 1)
  have hmul0 : polyMulModBits P u b = 0 := by
    unfold mixFwd at hdiff
    dsimp only at hdiff
    rw [hhi0, Nat.zero_shiftLeft, Nat.zero_xor, hsum_eq] at hdiff
    exact hdiff
  have hb0 : b = 0 := by
    have hpf := toPolyField_polyMulModBits ρ' hρ' u b
    rw [show firstIrredPoly ρ' hρ' = P from rfl, hmul0, toPolyField_zero] at hpf
    rcases mul_eq_zero.mp hpf.symm with hu0 | hb0'
    · have := (toPolyField_eq_zero_iff ρ' hρ' hu2).mp hu0; omega
    · exact (toPolyField_eq_zero_iff ρ' hρ' hb_lo).mp hb0'
  exact nat_xor_eq_zero.mp hb0

private lemma mixTheta_injOn {μ ρ' L v α : ℕ} (hρ' : 1 ≤ ρ') (hρ'μ : ρ' ≤ μ)
    (hL : 1 ≤ L) (hμL : μ ≤ L * ρ') (hv1 : 1 ≤ v) (hv2 : v < 2 ^ ρ')
    {x₁ x₂ : ℕ} (hx₁ : x₁ < 2 ^ μ) (hx₂ : x₂ < 2 ^ μ)
    (hEq : mixTheta μ ρ' (firstIrredPoly ρ' hρ') L v α x₁ =
      mixTheta μ ρ' (firstIrredPoly ρ' hρ') L v α x₂) : x₁ = x₂ := by
  set P := firstIrredPoly ρ' hρ'
  set u := polyInvBits ρ' hρ' v
  have hinv := polyInvBits_spec ρ' hρ' hv1 hv2
  -- By duality with the surjective map `mixFwd`, `x₁ ^^^ x₂` has dot product 0 with all `b < 2^μ`!
  have hdiff : mixTheta μ ρ' P L v α (x₁ ^^^ x₂) = 0 := by
    rw [mixTheta_xor, hEq, Nat.xor_self]
  set x := x₁ ^^^ x₂
  have hx_lt : x < 2 ^ μ := Nat.xor_lt_two_pow hx₁ hx₂
  have hall0 : ∀ b : Fin (2 ^ μ), bitParity μ (b.1 &&& x) = false := by
    intro b
    rw [← mixFwd_mixTheta_dual hρ' hρ'μ hL hμL hinv.2.2.2 b.2 hx_lt, hdiff,
      Nat.and_zero, bitParity_zero]
  by_contra hne
  have hx0 : x ≠ 0 := fun h => hne (nat_xor_eq_zero.mp h)
  have hcard := card_bitParity_false μ hx0 hx_lt
  have h0 : (Finset.univ.filter fun b : Fin (2 ^ μ) => bitParity μ (b.1 &&& x) = true).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _; rw [hall0 b]; decide
  rw [h0] at hcard
  have h2ge : 2 ≤ 2 ^ μ := Nat.le_self_pow (by omega) 2
  omega

/-- Explicit computable dual-Fourier mixing family `ℋ_expl` on `Fin (2 ^ μ)` (Lemma 7.3):
indexed by `Fin numH` where `numH = (Q - 1) * (if L = 1 then 1 else Q) ≤ Q * (Q - 1) ≤ 16 * μ^2 * r^2`.
Every element is an `𝔽₂`-linear bijection (`Nat.xor` homomorphism) directly computable by `mixTheta`,
and satisfies both `V_k` and `U_k` mixing inequalities for high-`k` cosets `x >>> (μ - k)` (`μ - ϱ ≤ k < μ`). -/
private def explMixRhoPrime (μ ϱ : ℕ) : ℕ :=
  min μ (Nat.clog 2 (2 * μ * 2 ^ ϱ))

private def explMixL (μ ϱ : ℕ) : ℕ :=
  let ρ' := explMixRhoPrime μ ϱ
  (μ + ρ' - 1) / ρ'

private def explMixNumH (μ ϱ : ℕ) : ℕ :=
  let Q := 2 ^ explMixRhoPrime μ ϱ
  let L := explMixL μ ϱ
  (Q - 1) * (if L = 1 then 1 else Q)

private def explMixThetaPerm (μ ϱ : ℕ) (hμ : 1 ≤ μ) (hϱ : ϱ ≤ μ)
    (idx : Fin (explMixNumH μ ϱ)) : Equiv.Perm (Fin (2 ^ μ)) :=
  let ρ' := explMixRhoPrime μ ϱ
  have hρ'1 : 1 ≤ ρ' := by
    unfold ρ' explMixRhoPrime
    have h2 : 2 ≤ 2 * μ * 2 ^ ϱ := by
      have : 1 ≤ 2 ^ ϱ := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hclog : 1 ≤ Nat.clog 2 (2 * μ * 2 ^ ϱ) := by
      by_contra h0; push Not at h0
      have hc0 : Nat.clog 2 (2 * μ * 2 ^ ϱ) = 0 := by omega
      have hle := Nat.le_pow_clog (b := 2) (by omega) (2 * μ * 2 ^ ϱ)
      rw [hc0, pow_zero] at hle; omega
    exact le_min hμ hclog
  have hρ'μ : ρ' ≤ μ := Nat.min_le_left _ _
  let L := explMixL μ ϱ
  have hL1 : 1 ≤ L := by
    unfold L explMixL
    exact Nat.div_pos (by omega) (by omega)
  have hμL : μ ≤ L * ρ' := by
    have hLdef : L = (μ + ρ' - 1) / ρ' := rfl
    rw [hLdef]
    have hdiv := Nat.div_add_mod (μ + ρ' - 1) ρ'
    have hmod := Nat.mod_lt (μ + ρ' - 1) (by omega : 0 < ρ')
    have hcomm : ρ' * ((μ + ρ' - 1) / ρ') = ((μ + ρ' - 1) / ρ') * ρ' := mul_comm _ _
    omega
  let Q := 2 ^ ρ'
  let P := firstIrredPoly ρ' hρ'1
  let A := if L = 1 then 1 else Q
  have hApos : 0 < A := by dsimp only [A]; split_ifs <;> positivity
  let v := idx.1 / A + 1
  let α := idx.1 % A
  have hv1 : 1 ≤ v := Nat.succ_le_succ (Nat.zero_le _)
  have hv2 : v < Q := by
    have hlt := idx.2
    unfold explMixNumH at hlt
    have hdiv_lt : idx.1 / A < Q - 1 := Nat.div_lt_of_lt_mul (by
      simpa [Q, A, L, ρ', mul_comm] using hlt)
    have hQ2 : 2 ≤ Q := Nat.le_self_pow (by omega) 2
    dsimp only [v]; omega
  have hinj : Function.Injective (fun x : Fin (2 ^ μ) =>
      (⟨mixTheta μ ρ' P L v α x.1, mixTheta_lt μ ρ' P L v α x.1⟩ : Fin (2 ^ μ))) := by
    intro x₁ x₂ hEq
    exact Fin.ext (mixTheta_injOn hρ'1 hρ'μ hL1 hμL hv1 hv2 x₁.2 x₂.2 (congrArg Fin.val hEq))
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)

private lemma explMixThetaPerm_xor (μ ϱ : ℕ) (hμ : 1 ≤ μ) (hϱ : ϱ ≤ μ)
    (idx : Fin (explMixNumH μ ϱ)) (x y : Fin (2 ^ μ)) :
    (explMixThetaPerm μ ϱ hμ hϱ idx ⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow x.2 y.2⟩).1 =
      (explMixThetaPerm μ ϱ hμ hϱ idx x).1 ^^^ (explMixThetaPerm μ ϱ hμ hϱ idx y).1 := by
  unfold explMixThetaPerm
  simp only [Equiv.ofBijective_apply]
  exact mixTheta_xor _ _ _ _ _ _ x.1 y.1

private lemma explMixNumH_bounds (μ ϱ : ℕ) (hμ : 1 ≤ μ) (_hϱ : ϱ ≤ μ) :
    0 < explMixNumH μ ϱ ∧
    explMixNumH μ ϱ ≤ 2 ^ explMixRhoPrime μ ϱ * (2 ^ explMixRhoPrime μ ϱ - 1) ∧
    explMixNumH μ ϱ ≤ 16 * μ ^ 2 * (2 ^ ϱ) ^ 2 := by
  set ρ' := explMixRhoPrime μ ϱ
  set Q := 2 ^ ρ'
  set L := explMixL μ ϱ
  have hρ'1 : 1 ≤ ρ' := by
    have h2 : 2 ≤ 2 * μ * 2 ^ ϱ := by
      have : 1 ≤ 2 ^ ϱ := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hclog : 1 ≤ Nat.clog 2 (2 * μ * 2 ^ ϱ) := by
      by_contra h0; push Not at h0
      have hc0 : Nat.clog 2 (2 * μ * 2 ^ ϱ) = 0 := by omega
      have hle := Nat.le_pow_clog (b := 2) (by omega) (2 * μ * 2 ^ ϱ)
      rw [hc0, pow_zero] at hle; omega
    exact le_min hμ hclog
  have hQ2 : 2 ≤ Q := Nat.le_self_pow (by omega) 2
  have hpos : 0 < explMixNumH μ ϱ := by
    unfold explMixNumH
    change 0 < (Q - 1) * (if L = 1 then 1 else Q)
    have hQ1 : 0 < Q - 1 := by omega
    split_ifs
    · exact Nat.mul_pos hQ1 (by omega)
    · exact Nat.mul_pos hQ1 (by omega)
  have hleQ : explMixNumH μ ϱ ≤ Q * (Q - 1) := by
    unfold explMixNumH
    change (Q - 1) * (if L = 1 then 1 else Q) ≤ Q * (Q - 1)
    split_ifs
    · nlinarith
    · rw [mul_comm]
  have hQ_le : Q ≤ 4 * μ * 2 ^ ϱ := by
    have hle1 : ρ' ≤ Nat.clog 2 (2 * μ * 2 ^ ϱ) := Nat.min_le_right _ _
    have hpow1 : Q ≤ 2 ^ Nat.clog 2 (2 * μ * 2 ^ ϱ) := Nat.pow_le_pow_right (by omega) hle1
    have h2m : 2 ≤ 2 * μ * 2 ^ ϱ := by
      have : 1 ≤ 2 ^ ϱ := Nat.one_le_pow _ _ (by omega); nlinarith
    have hcpos : 1 ≤ Nat.clog 2 (2 * μ * 2 ^ ϱ) := by
      by_contra h0; push Not at h0
      have hc0 : Nat.clog 2 (2 * μ * 2 ^ ϱ) = 0 := by omega
      have := Nat.le_pow_clog (b := 2) (by omega) (2 * μ * 2 ^ ϱ)
      rw [hc0, pow_zero] at this; omega
    have hlt : 2 ^ (Nat.clog 2 (2 * μ * 2 ^ ϱ) - 1) < 2 * μ * 2 ^ ϱ :=
      Nat.pow_pred_clog_lt_self (b := 2) (by omega) (by omega : 1 < 2 * μ * 2 ^ ϱ)
    have hpow : 2 ^ Nat.clog 2 (2 * μ * 2 ^ ϱ) = 2 * 2 ^ (Nat.clog 2 (2 * μ * 2 ^ ϱ) - 1) := by
      have : Nat.clog 2 (2 * μ * 2 ^ ϱ) = (Nat.clog 2 (2 * μ * 2 ^ ϱ) - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have h4 : 2 * (2 * μ * 2 ^ ϱ) = 4 * μ * 2 ^ ϱ := by ring
    omega
  refine ⟨hpos, hleQ, ?_⟩
  have hQsq : Q * (Q - 1) ≤ Q * Q := Nat.mul_le_mul_left Q (Nat.sub_le Q 1)
  have h16 : Q * Q ≤ 16 * μ ^ 2 * (2 ^ ϱ) ^ 2 := by nlinarith
  exact le_trans hleQ (le_trans hQsq h16)

/-- Complete explicit dual-Fourier mixing inequalities for `explMixThetaPerm`! -/
private lemma explMix_bounds (μ ϱ : ℕ) (hμ : 1 ≤ μ) (hϱ : ϱ ≤ μ)
    (g : Fin (2 ^ μ) → ℝ) (k : ℕ) (hk_lo : μ - ϱ ≤ k) (hk_hi : k < μ) :
    let d : ℕ := μ - k
    let r : ℕ := 2 ^ ϱ
    let S : Fin (explMixNumH μ ϱ) → Fin (2 ^ k) → ℝ := fun idx c =>
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
        (explMixThetaPerm μ ϱ hμ hϱ idx x).1 >>> (μ - k) = c.1), g x
    let Sbar : ℝ := (∑ x : Fin (2 ^ μ), g x) / (2 ^ k : ℝ)
    let Vk : Fin (explMixNumH μ ϱ) → ℝ := fun idx => ∑ c : Fin (2 ^ k), (S idx c - Sbar) ^ 2
    let Uk : Fin (explMixNumH μ ϱ) → ℝ := fun idx =>
      (∑ c : Fin (2 ^ k), (S idx c) ^ 2) - ∑ x : Fin (2 ^ μ), (g x) ^ 2
    (∑ idx : Fin (explMixNumH μ ϱ), Vk idx) / (explMixNumH μ ϱ : ℝ) ≤
      (1 + (2 ^ d : ℝ) / (2 * (r : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 ∧
    (∑ idx : Fin (explMixNumH μ ϱ), Uk idx) / (explMixNumH μ ϱ : ℝ) ≤
      (2 ^ k : ℝ)⁻¹ * (∑ x : Fin (2 ^ μ), g x) ^ 2 +
        ((2 ^ d : ℝ) / (2 * (r : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 := by
  intro d r S Sbar Vk Uk
  set ρ' := explMixRhoPrime μ ϱ
  set Q := 2 ^ ρ'
  set L := explMixL μ ϱ
  have hρ'1 : 1 ≤ ρ' := by
    have h2 : 2 ≤ 2 * μ * 2 ^ ϱ := by
      have : 1 ≤ 2 ^ ϱ := Nat.one_le_pow _ _ (by omega); nlinarith
    have hclog : 1 ≤ Nat.clog 2 (2 * μ * 2 ^ ϱ) := by
      by_contra h0; push Not at h0
      have hc0 : Nat.clog 2 (2 * μ * 2 ^ ϱ) = 0 := by omega
      have := Nat.le_pow_clog (b := 2) (by omega) (2 * μ * 2 ^ ϱ)
      rw [hc0, pow_zero] at this; omega
    exact le_min hμ hclog
  have hρ'μ : ρ' ≤ μ := Nat.min_le_left _ _
  have hL1 : 1 ≤ L := Nat.div_pos (by omega) (by omega)
  have hμL : μ ≤ L * ρ' := by
    have hLdef : L = (μ + ρ' - 1) / ρ' := rfl
    rw [hLdef]
    have hdiv := Nat.div_add_mod (μ + ρ' - 1) ρ'
    have hmod := Nat.mod_lt (μ + ρ' - 1) (by omega : 0 < ρ')
    have hcomm : ρ' * ((μ + ρ' - 1) / ρ') = ((μ + ρ' - 1) / ρ') * ρ' := mul_comm _ _
    omega
  have hd1 : 1 ≤ d := by omega
  have hdϱ : d ≤ ϱ := by omega
  have hϱρ' : ϱ ≤ ρ' := by
    unfold ρ' explMixRhoPrime
    apply le_min hϱ
    by_contra hlt; push Not at hlt
    have h1 := Nat.le_pow_clog (b := 2) (by omega) (2 * μ * 2 ^ ϱ)
    have h2 : 2 ^ Nat.clog 2 (2 * μ * 2 ^ ϱ) < 2 ^ ϱ := Nat.pow_lt_pow_right (by omega) hlt
    have h3 : 2 ^ ϱ ≤ 2 * μ * 2 ^ ϱ := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hdρ' : d ≤ ρ' := le_trans hdϱ hϱρ'
  set P := firstIrredPoly ρ' hρ'1
  set A := if L = 1 then 1 else Q
  have hApos : 0 < A := by dsimp only [A]; split_ifs <;> positivity
  have hQ2 : 2 ≤ Q := Nat.le_self_pow (by omega) 2
  have hnumH_pos : 0 < explMixNumH μ ϱ := (explMixNumH_bounds μ ϱ hμ hϱ).1
  have hnumH_ne : (explMixNumH μ ϱ : ℝ) ≠ 0 := by exact_mod_cast (by omega : explMixNumH μ ϱ ≠ 0)
  have h2k_ne : (2 ^ k : ℝ) ≠ 0 := by positivity
  -- Define matching forward permutation `M_idx` for each `idx : Fin (explMixNumH μ ϱ)`
  let vOf (idx : Fin (explMixNumH μ ϱ)) : ℕ := idx.1 / A + 1
  let αOf (idx : Fin (explMixNumH μ ϱ)) : ℕ := idx.1 % A
  have hv_bnd : ∀ idx, 1 ≤ vOf idx ∧ vOf idx < Q := fun idx => by
    have hlt := idx.2
    unfold explMixNumH at hlt
    have hdiv_lt : idx.1 / A < Q - 1 := Nat.div_lt_of_lt_mul (by
      simpa [Q, A, L, ρ', mul_comm] using hlt)
    dsimp only [vOf]; exact ⟨Nat.succ_le_succ (Nat.zero_le _), by omega⟩
  let uOf (idx : Fin (explMixNumH μ ϱ)) : ℕ := polyInvBits ρ' hρ'1 (vOf idx)
  have hu_spec : ∀ idx, 1 ≤ uOf idx ∧ uOf idx < Q ∧
      polyMulModBits P (uOf idx) (vOf idx) = 1 := fun idx => by
    have hsp := polyInvBits_spec ρ' hρ'1 (hv_bnd idx).1 (hv_bnd idx).2
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.2⟩
  let M_perm (idx : Fin (explMixNumH μ ϱ)) : Equiv.Perm (Fin (2 ^ μ)) :=
    have hinj : Function.Injective (fun b : Fin (2 ^ μ) =>
        (⟨mixFwd μ ρ' P L (uOf idx) (αOf idx) b.1,
          mixFwd_lt μ ρ' L (uOf idx) (αOf idx) b.1 hρ'1 hρ'μ b.2⟩ : Fin (2 ^ μ))) := by
      intro b₁ b₂ hEq
      exact Fin.ext (mixFwd_injOn hρ'1 hρ'μ hL1 (hu_spec idx).1 (hu_spec idx).2.1
        b₁.2 b₂.2 (congrArg Fin.val hEq))
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  have hdual : ∀ (idx : Fin (explMixNumH μ ϱ)) (b x : Fin (2 ^ μ)),
      bitParity μ ((M_perm idx b).1 &&& (explMixThetaPerm μ ϱ hμ hϱ idx x).1) =
        bitParity μ (b.1 &&& x.1) := by
    intro idx b x
    exact mixFwd_mixTheta_dual hρ'1 hρ'μ hL1 hμL (hu_spec idx).2.2 b.2 x.2
  -- Key hit-probability bound: for every nonzero `b : Fin (2^μ)`, fraction of `idx` with
  -- `(M_perm idx b).1 % 2 ^ d = 0` is `≤ (2^d)⁻¹ + (2 * r)⁻¹`!
  set B_hit : ℝ := (2 ^ d : ℝ)⁻¹ + (2 * (r : ℝ))⁻¹
  have hB_nonneg : 0 ≤ B_hit := by positivity
  have hhit : ∀ b : Fin (2 ^ μ), b.1 ≠ 0 →
      ((Finset.univ.filter fun idx : Fin (explMixNumH μ ϱ) =>
          (M_perm idx b).1 % 2 ^ d = 0).card : ℝ) / (explMixNumH μ ϱ : ℝ) ≤ B_hit := by
    intro b hb0
    -- Write `P_b(α) := sumLow(b, α)` in `PolyField ρ' hρ'1`
    let sumLowOf (α : ℕ) : ℕ :=
      (List.range L).foldl
        (fun acc m => acc ^^^ polyMulModBits P (polyPowModBits P α m) ((b.1 >>> (m * ρ')) % 2 ^ ρ')) 0
    have hsumLow_lt : ∀ α, sumLowOf α < Q := by
      intro α
      have hf : ∀ n : ℕ,
          (List.range n).foldl
            (fun acc m => acc ^^^ polyMulModBits P (polyPowModBits P α m) ((b.1 >>> (m * ρ')) % 2 ^ ρ')) 0 < Q := by
        intro n; induction n with
        | zero => positivity
        | succ n ihn =>
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact Nat.xor_lt_two_pow ihn (polyMulModBits_lt ρ' hρ'1 _ _)
      exact hf L
    have hmod_low : ∀ idx : Fin (explMixNumH μ ϱ),
        (M_perm idx b).1 % 2 ^ d = polyMulModBits P (uOf idx) (sumLowOf (αOf idx)) % 2 ^ d := by
      intro idx
      change mixFwd μ ρ' P L (uOf idx) (αOf idx) b.1 % 2 ^ d = _
      unfold mixFwd
      dsimp only
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftLeft]
      by_cases hi : i < d
      · have hnot : ¬ ρ' ≤ i := by omega
        simp [hi, hnot, sumLowOf]
      · simp [hi]
    -- Count hits by splitting on `sumLowOf (αOf idx) = 0` vs `≠ 0`:
    -- (a) If `sumLowOf α ≠ 0`: as `v` ranges over `[1, Q-1]`, `u = inv(v)` ranges over `[1, Q-1]`,
    --     so `u * sumLowOf α` ranges over `[1, Q-1]`, hitting multiples of `2^d` exactly `2^{ρ' - d} - 1` times!
    -- (b) Number of `α < A` with `sumLowOf α = 0` is `0` if `L = 1`, and `≤ L - 1` if `L > 1`
    --     (polynomial of degree `≤ L - 1` over `PolyField ρ' hρ'1`, not identically zero since `b ≠ 0`)!
    have hzero_α : (Finset.univ.filter fun α : Fin A => sumLowOf α.1 = 0).card ≤ L - 1 := by
      by_cases hL_eq1 : L = 1
      · have hA1 : A = 1 := by simp [A, hL_eq1]
        have hμ_eq_ρ' : μ = ρ' := by
          have : μ ≤ 1 * ρ' := by simpa [hL_eq1] using hμL
          omega
        have hcard0 : (Finset.univ.filter fun α : Fin A => sumLowOf α.1 = 0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro α _
          have hb_ltQ : b.1 < Q := by simpa [Q, hμ_eq_ρ'] using b.2
          have hsum_b : sumLowOf α.1 = b.1 := by
            simp only [sumLowOf, hL_eq1, List.range_one, List.foldl_cons, List.foldl_nil,
              Nat.zero_xor, Nat.zero_mul, Nat.shiftRight_zero, polyPowModBits]
            have hmodb : b.1 % 2 ^ ρ' = b.1 := Nat.mod_eq_of_lt hb_ltQ
            rw [hmodb]
            apply toPolyField_injOn ρ' hρ'1 (polyMulModBits_lt ρ' hρ'1 _ _) hb_ltQ
            rw [toPolyField_polyMulModBits, toPolyField_one, one_mul]
          rw [hsum_b]; exact hb0
        omega
      · have hAQ : A = Q := by simp [A, hL_eq1]
        -- Build polynomial `polyB : Polynomial (PolyField ρ' hρ'1)` of degree `< L` with
        -- `polyB.eval (toPolyField α) = toPolyField (sumLowOf α)` and `polyB ≠ 0`!
        let polyB : Polynomial (PolyField ρ' hρ'1) :=
          ∑ m ∈ Finset.range L,
            Polynomial.C (toPolyField ρ' hρ'1 ((b.1 >>> (m * ρ')) % 2 ^ ρ')) * Polynomial.X ^ m
        have heval : ∀ α : ℕ, polyB.eval (toPolyField ρ' hρ'1 α) =
            toPolyField ρ' hρ'1 (sumLowOf α) := by
          intro α
          have hf : ∀ n : ℕ,
              toPolyField ρ' hρ'1 ((List.range n).foldl
                (fun acc m => acc ^^^ polyMulModBits P (polyPowModBits P α m) ((b.1 >>> (m * ρ')) % 2 ^ ρ')) 0) =
              ∑ m ∈ Finset.range n,
                toPolyField ρ' hρ'1 ((b.1 >>> (m * ρ')) % 2 ^ ρ') * (toPolyField ρ' hρ'1 α) ^ m := by
            intro n; induction n with
            | zero => simp [toPolyField_zero]
            | succ n ihn =>
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                Finset.sum_range_succ, toPolyField_xor, ihn,
                show P = firstIrredPoly ρ' hρ'1 from rfl,
                toPolyField_polyMulModBits, toPolyField_polyPowModBits, mul_comm]
          rw [hf L]
          simp [polyB, Polynomial.eval_finsetSum]
        have hpoly_ne : polyB ≠ 0 := by
          -- Since `b ≠ 0` and `b < 2^μ ≤ 2^(L * ρ')`, some chunk `m < L` is nonzero!
          have hex_m : ∃ m : ℕ, m < L ∧ (b.1 >>> (m * ρ')) % 2 ^ ρ' ≠ 0 := by
            by_contra hall; push Not at hall
            apply hb0
            apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.zero_testBit]
            by_cases hi : i < μ
            · have hm_lt : i / ρ' < L := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hi (by rw [mul_comm]; exact hμL))
              have hchunk0 := hall (i / ρ') hm_lt
              have htb := congrArg (fun z => Nat.testBit z (i % ρ')) hchunk0
              rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.zero_testBit] at htb
              have hlt_mod : i % ρ' < ρ' := Nat.mod_lt i (by omega)
              simp only [hlt_mod, decide_true, Bool.true_and] at htb
              have hdiv_mod : i / ρ' * ρ' + i % ρ' = i := by
                rw [mul_comm]; exact Nat.div_add_mod i ρ'
              simpa [hdiv_mod] using htb
            · exact Nat.testBit_eq_false_of_lt
                (lt_of_lt_of_le b.2 (Nat.pow_le_pow_right (by omega) (by omega)))
          obtain ⟨m, hmL, hcm_ne⟩ := hex_m
          intro h0
          have hc := congrArg (fun p => p.coeff m) h0
          simp only [polyB, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_zero] at hc
          rw [Finset.sum_eq_single m] at hc
          · simp only [ite_true] at hc
            exact hcm_ne ((toPolyField_eq_zero_iff ρ' hρ'1 (Nat.mod_lt _ (by positivity))).mp hc)
          · intro j _ hjm; simp [Ne.symm hjm]
          · intro hmem; exact absurd (Finset.mem_range.mpr hmL) hmem
        have hdeg_le : polyB.natDegree ≤ L - 1 := by
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro m hm
          have hmL := Finset.mem_range.mp hm
          exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)
        -- Every `α : Fin A` with `sumLowOf α.1 = 0` gives a distinct root `toPolyField α.1` of `polyB`!
        have hcard_le_roots : (Finset.univ.filter fun α : Fin A => sumLowOf α.1 = 0).card ≤
            polyB.roots.card := by
          let img : Finset (PolyField ρ' hρ'1) :=
            (Finset.univ.filter fun α : Fin A => sumLowOf α.1 = 0).image
              (fun α : Fin A => toPolyField ρ' hρ'1 α.1)
          have hcard_img : img.card = (Finset.univ.filter fun α : Fin A => sumLowOf α.1 = 0).card := by
            apply Finset.card_image_of_injOn
            intro α₁ _ α₂ _ hEq
            have h1lt : α₁.1 < 2 ^ ρ' := by change α₁.1 < Q; rw [← hAQ]; exact α₁.2
            have h2lt : α₂.1 < 2 ^ ρ' := by change α₂.1 < Q; rw [← hAQ]; exact α₂.2
            exact Fin.ext (toPolyField_injOn ρ' hρ'1 h1lt h2lt hEq)
          rw [← hcard_img]
          have hsub : img.val ≤ polyB.roots := by
            rw [Multiset.le_iff_subset img.nodup]
            intro z hz
            rw [Finset.mem_val] at hz
            obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hz
            have h0 := (Finset.mem_filter.mp hα).2
            rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def, heval α.1, h0, toPolyField_zero]
          exact Multiset.card_le_card hsub
        exact le_trans hcard_le_roots (le_trans (Polynomial.card_roots' polyB) hdeg_le)
    -- Count hits for each fixed `α` with `sumLowOf α ≠ 0`: at most `2^{ρ' - d} - 1` values of `v`!
    have hhit_nz : ∀ α : Fin A, sumLowOf α.1 ≠ 0 →
        (Finset.univ.filter fun v' : Fin (Q - 1) =>
          polyMulModBits P (polyInvBits ρ' hρ'1 (v'.1 + 1)) (sumLowOf α.1) % 2 ^ d = 0).card =
          2 ^ (ρ' - d) - 1 := by
      intro α hnz
      have hcard_target :
          ((Finset.range (2 ^ (ρ' - d))).erase 0).card = 2 ^ (ρ' - d) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by positivity)), Finset.card_range]
      rw [← hcard_target]
      refine Finset.card_bij
        (fun v' _ => polyMulModBits P (polyInvBits ρ' hρ'1 (v'.1 + 1)) (sumLowOf α.1) / 2 ^ d)
        ?_ ?_ ?_
      · intro v' hv'
        have hmod0 := (Finset.mem_filter.mp hv').2
        have hsp := polyInvBits_spec ρ' hρ'1 (a := v'.1 + 1) (by omega) (by omega)
        set prod := polyMulModBits P (polyInvBits ρ' hρ'1 (v'.1 + 1)) (sumLowOf α.1)
        have hprod_lt : prod < 2 ^ ρ' := polyMulModBits_lt ρ' hρ'1 _ _
        have hprod_ne0 : prod ≠ 0 := by
          intro h0
          have hpf : toPolyField ρ' hρ'1 prod =
              toPolyField ρ' hρ'1 (polyInvBits ρ' hρ'1 (v'.1 + 1)) * toPolyField ρ' hρ'1 (sumLowOf α.1) :=
            toPolyField_polyMulModBits ρ' hρ'1 (polyInvBits ρ' hρ'1 (v'.1 + 1)) (sumLowOf α.1)
          rw [h0, toPolyField_zero] at hpf
          rcases mul_eq_zero.mp hpf.symm with h1 | h2
          · have := (toPolyField_eq_zero_iff ρ' hρ'1 hsp.2.1).mp h1; omega
          · exact hnz ((toPolyField_eq_zero_iff ρ' hρ'1 (hsumLow_lt α.1)).mp h2)
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr ?_⟩
        · intro hdiv0
          have h1 := Nat.div_add_mod prod (2 ^ d)
          rw [hdiv0, hmod0] at h1; omega
        · have hpow : 2 ^ ρ' = 2 ^ d * 2 ^ (ρ' - d) := by rw [← pow_add, Nat.add_sub_of_le hdρ']
          exact Nat.div_lt_of_lt_mul (by linarith)
      · intro v₁ hv₁ v₂ hv₂ hdiv_eq
        have hmod1 := (Finset.mem_filter.mp hv₁).2
        have hmod2 := (Finset.mem_filter.mp hv₂).2
        have hprod_eq :
            polyMulModBits P (polyInvBits ρ' hρ'1 (v₁.1 + 1)) (sumLowOf α.1) =
            polyMulModBits P (polyInvBits ρ' hρ'1 (v₂.1 + 1)) (sumLowOf α.1) := by
          have h1 := Nat.div_add_mod (polyMulModBits P (polyInvBits ρ' hρ'1 (v₁.1 + 1)) (sumLowOf α.1)) (2 ^ d)
          have h2 := Nat.div_add_mod (polyMulModBits P (polyInvBits ρ' hρ'1 (v₂.1 + 1)) (sumLowOf α.1)) (2 ^ d)
          rw [hmod1, add_zero] at h1
          rw [hmod2, add_zero] at h2
          rw [← h1, ← h2, hdiv_eq]
        have hpf1 : toPolyField ρ' hρ'1 (polyMulModBits P (polyInvBits ρ' hρ'1 (v₁.1 + 1)) (sumLowOf α.1)) =
            toPolyField ρ' hρ'1 (polyInvBits ρ' hρ'1 (v₁.1 + 1)) * toPolyField ρ' hρ'1 (sumLowOf α.1) :=
          toPolyField_polyMulModBits ρ' hρ'1 (polyInvBits ρ' hρ'1 (v₁.1 + 1)) (sumLowOf α.1)
        have hpf2 : toPolyField ρ' hρ'1 (polyMulModBits P (polyInvBits ρ' hρ'1 (v₂.1 + 1)) (sumLowOf α.1)) =
            toPolyField ρ' hρ'1 (polyInvBits ρ' hρ'1 (v₂.1 + 1)) * toPolyField ρ' hρ'1 (sumLowOf α.1) :=
          toPolyField_polyMulModBits ρ' hρ'1 (polyInvBits ρ' hρ'1 (v₂.1 + 1)) (sumLowOf α.1)
        have hs_nz : toPolyField ρ' hρ'1 (sumLowOf α.1) ≠ 0 := by
          rw [ne_eq, toPolyField_eq_zero_iff ρ' hρ'1 (hsumLow_lt α.1)]; exact hnz
        have hinv_eq : toPolyField ρ' hρ'1 (polyInvBits ρ' hρ'1 (v₁.1 + 1)) =
            toPolyField ρ' hρ'1 (polyInvBits ρ' hρ'1 (v₂.1 + 1)) :=
          mul_right_cancel₀ hs_nz (by rw [← hpf1, ← hpf2, hprod_eq])
        have hv1_lt : v₁.1 + 1 < 2 ^ ρ' := by have := v₁.2; omega
        have hv2_lt : v₂.1 + 1 < 2 ^ ρ' := by have := v₂.2; omega
        have hsp1 := polyInvBits_spec ρ' hρ'1 (a := v₁.1 + 1) (by omega) hv1_lt
        have hsp2 := polyInvBits_spec ρ' hρ'1 (a := v₂.1 + 1) (by omega) hv2_lt
        have hv1_pf : toPolyField ρ' hρ'1 (v₁.1 + 1) * toPolyField ρ' hρ'1 (polyInvBits ρ' hρ'1 (v₁.1 + 1)) = 1 := by
          rw [← toPolyField_polyMulModBits, hsp1.2.2.1, toPolyField_one]
        have hv2_pf : toPolyField ρ' hρ'1 (v₂.1 + 1) * toPolyField ρ' hρ'1 (polyInvBits ρ' hρ'1 (v₂.1 + 1)) = 1 := by
          rw [← toPolyField_polyMulModBits, hsp2.2.2.1, toPolyField_one]
        have hinv_nz : toPolyField ρ' hρ'1 (polyInvBits ρ' hρ'1 (v₁.1 + 1)) ≠ 0 := by
          rw [ne_eq, toPolyField_eq_zero_iff ρ' hρ'1 hsp1.2.1]; omega
        have hv_pf_eq : toPolyField ρ' hρ'1 (v₁.1 + 1) = toPolyField ρ' hρ'1 (v₂.1 + 1) :=
          mul_right_cancel₀ hinv_nz (by rw [hv1_pf, hinv_eq, hv2_pf])
        have hval := toPolyField_injOn ρ' hρ'1 hv1_lt hv2_lt hv_pf_eq
        exact Fin.ext (by omega)
      · intro q hq
        have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
        have hq_lt : q < 2 ^ (ρ' - d) := Finset.mem_range.mp (Finset.mem_erase.mp hq).2
        set y := 2 ^ d * q
        have hy1 : 1 ≤ y :=
          Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hq0)
        have hy_lt : y < Q := by
          have hpow : Q = 2 ^ d * 2 ^ (ρ' - d) := by rw [← pow_add, Nat.add_sub_of_le hdρ']
          rw [hpow]; exact Nat.mul_lt_mul_of_pos_left hq_lt (by positivity)
        have hy_inv := polyInvBits_spec ρ' hρ'1 hy1 hy_lt
        set v := polyMulModBits P (sumLowOf α.1) (polyInvBits ρ' hρ'1 y)
        have hv_lt : v < Q := polyMulModBits_lt ρ' hρ'1 _ _
        have hv1 : 1 ≤ v := by
          by_contra h0; push Not at h0
          have hv0 : v = 0 := by omega
          have hpf : toPolyField ρ' hρ'1 v =
              toPolyField ρ' hρ'1 (sumLowOf α.1) * toPolyField ρ' hρ'1 (polyInvBits ρ' hρ'1 y) :=
            toPolyField_polyMulModBits ρ' hρ'1 _ _
          rw [hv0, toPolyField_zero] at hpf
          rcases mul_eq_zero.mp hpf.symm with h1 | h2
          · exact hnz ((toPolyField_eq_zero_iff ρ' hρ'1 (hsumLow_lt α.1)).mp h1)
          · have := (toPolyField_eq_zero_iff ρ' hρ'1 hy_inv.2.1).mp h2; omega
        have hv_inv := polyInvBits_spec ρ' hρ'1 hv1 hv_lt
        have hprod_y : polyMulModBits P (polyInvBits ρ' hρ'1 v) (sumLowOf α.1) = y := by
          apply toPolyField_injOn ρ' hρ'1 (polyMulModBits_lt ρ' hρ'1 _ _) hy_lt
          have hv_ne : toPolyField ρ' hρ'1 v ≠ 0 := by
            rw [ne_eq, toPolyField_eq_zero_iff ρ' hρ'1 hv_lt]; omega
          have hy_ne : toPolyField ρ' hρ'1 y ≠ 0 := by
            rw [ne_eq, toPolyField_eq_zero_iff ρ' hρ'1 hy_lt]; omega
          have hpfv : toPolyField ρ' hρ'1 v * toPolyField ρ' hρ'1 (polyInvBits ρ' hρ'1 v) = 1 := by
            rw [← toPolyField_polyMulModBits, hv_inv.2.2.1, toPolyField_one]
          have hpfy : toPolyField ρ' hρ'1 y * toPolyField ρ' hρ'1 (polyInvBits ρ' hρ'1 y) = 1 := by
            rw [← toPolyField_polyMulModBits, hy_inv.2.2.1, toPolyField_one]
          have hv_def : toPolyField ρ' hρ'1 v =
              toPolyField ρ' hρ'1 (sumLowOf α.1) * toPolyField ρ' hρ'1 (polyInvBits ρ' hρ'1 y) :=
            toPolyField_polyMulModBits ρ' hρ'1 _ _
          rw [toPolyField_polyMulModBits]
          apply mul_left_cancel₀ hv_ne
          calc toPolyField ρ' hρ'1 v * (toPolyField ρ' hρ'1 (polyInvBits ρ' hρ'1 v) * toPolyField ρ' hρ'1 (sumLowOf α.1))
              = (toPolyField ρ' hρ'1 v * toPolyField ρ' hρ'1 (polyInvBits ρ' hρ'1 v)) * toPolyField ρ' hρ'1 (sumLowOf α.1) := by ring
            _ = toPolyField ρ' hρ'1 (sumLowOf α.1) := by rw [hpfv, one_mul]
            _ = toPolyField ρ' hρ'1 (sumLowOf α.1) * (toPolyField ρ' hρ'1 y * toPolyField ρ' hρ'1 (polyInvBits ρ' hρ'1 y)) := by rw [hpfy, mul_one]
            _ = toPolyField ρ' hρ'1 v * toPolyField ρ' hρ'1 y := by rw [hv_def]; ring
        refine ⟨⟨v - 1, by omega⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have : v - 1 + 1 = v := by omega
          rw [this, hprod_y]
          exact Nat.mul_mod_right (2 ^ d) q
        · have : v - 1 + 1 = v := by omega
          rw [this, hprod_y]
          exact Nat.mul_div_cancel_left q (by positivity)
    -- Combine both counts across all `(v', α) ∈ Fin (Q - 1) × Fin A`!
    have hcard_total :
        (Finset.univ.filter fun idx : Fin (explMixNumH μ ϱ) => (M_perm idx b).1 % 2 ^ d = 0).card ≤
          (Q - 1) * (L - 1) + A * (2 ^ (ρ' - d) - 1) := by
      -- Reindex `idx : Fin ((Q - 1) * A)` as `(v', α) : Fin (Q - 1) × Fin A`
      have hbij :
          (Finset.univ.filter fun idx : Fin (explMixNumH μ ϱ) => (M_perm idx b).1 % 2 ^ d = 0).card =
          ∑ α : Fin A, (Finset.univ.filter fun v' : Fin (Q - 1) =>
            polyMulModBits P (polyInvBits ρ' hρ'1 (v'.1 + 1)) (sumLowOf α.1) % 2 ^ d = 0).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij
          (fun idx _ => ⟨⟨αOf idx, Nat.mod_lt _ hApos⟩, ⟨vOf idx - 1, by have := hv_bnd idx; omega⟩⟩)
          ?_ ?_ ?_
        · intro idx hidx
          have h0 := (Finset.mem_filter.mp hidx).2
          rw [hmod_low idx] at h0
          refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hv1' : vOf idx - 1 + 1 = vOf idx := by have := hv_bnd idx; omega
          rw [hv1']; exact h0
        · intro i₁ _ i₂ _ hEq
          have hα : αOf i₁ = αOf i₂ := congrArg (fun p => p.1.1) hEq
          have hv : vOf i₁ - 1 = vOf i₂ - 1 := congrArg (fun p => p.2.1) hEq
          have hv' : i₁.1 / A = i₂.1 / A := by
            dsimp only [vOf] at hv
            simpa only [Nat.add_sub_cancel] using hv
          have h1 := Nat.div_add_mod i₁.1 A
          have h2 := Nat.div_add_mod i₂.1 A
          have hmod_eq : i₁.1 % A = i₂.1 % A := hα
          exact Fin.ext (by rw [← h1, ← h2, hv', hmod_eq])
        · intro p hp
          have h0 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
          have hlt : p.2.1 * A + p.1.1 < explMixNumH μ ϱ := by
            unfold explMixNumH
            change p.2.1 * A + p.1.1 < (Q - 1) * A
            have h1 : (p.2.1 + 1) * A ≤ (Q - 1) * A := Nat.mul_le_mul_right A (by omega)
            have h2 := p.1.2
            nlinarith
          have hdiv : (p.2.1 * A + p.1.1) / A = p.2.1 := by
            rw [mul_comm p.2.1 A, Nat.mul_add_div hApos, Nat.div_eq_of_lt p.1.2, add_zero]
          have hmod : (p.2.1 * A + p.1.1) % A = p.1.1 := by
            rw [Nat.mul_add_mod', Nat.mod_eq_of_lt p.1.2]
          refine ⟨⟨p.2.1 * A + p.1.1, hlt⟩, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [hmod_low]
            simpa [uOf, vOf, αOf, hdiv, hmod] using h0
          · ext <;> simp [vOf, αOf, hdiv, hmod]
      rw [hbij]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun α : Fin A => sumLowOf α.1 = 0)]
      have hpart1 :
          ∑ α ∈ Finset.univ.filter (fun α : Fin A => sumLowOf α.1 = 0),
            (Finset.univ.filter fun v' : Fin (Q - 1) =>
              polyMulModBits P (polyInvBits ρ' hρ'1 (v'.1 + 1)) (sumLowOf α.1) % 2 ^ d = 0).card ≤
          (Q - 1) * (L - 1) := by
        calc _ ≤ ∑ _α ∈ Finset.univ.filter (fun α : Fin A => sumLowOf α.1 = 0), (Q - 1) := by
              refine Finset.sum_le_sum fun α _ => ?_
              exact le_trans (Finset.card_filter_le _ _) (by simp)
          _ = (Finset.univ.filter (fun α : Fin A => sumLowOf α.1 = 0)).card * (Q - 1) := by
              simp [Finset.sum_const, smul_eq_mul]
          _ ≤ (L - 1) * (Q - 1) := Nat.mul_le_mul_right _ hzero_α
          _ = (Q - 1) * (L - 1) := mul_comm _ _
      have hpart2 :
          ∑ α ∈ Finset.univ.filter (fun α : Fin A => ¬sumLowOf α.1 = 0),
            (Finset.univ.filter fun v' : Fin (Q - 1) =>
              polyMulModBits P (polyInvBits ρ' hρ'1 (v'.1 + 1)) (sumLowOf α.1) % 2 ^ d = 0).card ≤
          A * (2 ^ (ρ' - d) - 1) := by
        have heq_each : ∀ α ∈ Finset.univ.filter (fun α : Fin A => ¬sumLowOf α.1 = 0),
            (Finset.univ.filter fun v' : Fin (Q - 1) =>
              polyMulModBits P (polyInvBits ρ' hρ'1 (v'.1 + 1)) (sumLowOf α.1) % 2 ^ d = 0).card =
            2 ^ (ρ' - d) - 1 := fun α hα => hhit_nz α (Finset.mem_filter.mp hα).2
        rw [Finset.sum_congr rfl heq_each, Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (le_trans (Finset.card_filter_le _ _) (by simp))
      omega
    -- Divide by `explMixNumH μ ϱ = (Q - 1) * A`!
    have hnumH_eq : (explMixNumH μ ϱ : ℝ) = ((Q - 1 : ℕ) : ℝ) * (A : ℝ) := by
      have hnat : explMixNumH μ ϱ = (Q - 1) * A := rfl
      rw [hnat, Nat.cast_mul]
    have hQ1_pos : (0 : ℝ) < ((Q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Q - 1)
    have hA_posR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hApos
    have hterm1 : ((L - 1 : ℕ) : ℝ) / (A : ℝ) ≤ (2 * (r : ℝ))⁻¹ := by
      by_cases hL1' : L = 1
      · simp [hL1']
      · have hAQ : A = Q := by simp [A, hL1']
        have hρ'_ge : 2 * μ * r ≤ Q := by
          have hμ_gt : Nat.clog 2 (2 * μ * r) < μ := by
            by_contra hge; push Not at hge
            have hρ'eq : ρ' = μ := Nat.min_eq_left hge
            have : L = 1 := by
              have hLdef : L = (μ + ρ' - 1) / ρ' := rfl
              rw [hLdef, hρ'eq]
              have hsub : μ + μ - 1 = (μ - 1) + μ := by omega
              rw [hsub, Nat.add_div_right _ (by omega), Nat.div_eq_of_lt (by omega)]
            exact hL1' this
          have hρ'eq : ρ' = Nat.clog 2 (2 * μ * r) := Nat.min_eq_right (le_of_lt hμ_gt)
          rw [show Q = 2 ^ ρ' from rfl, hρ'eq]
          exact Nat.le_pow_clog (b := 2) (by omega) _
        have hL_le_μ : L - 1 ≤ μ := by
          have hLdef : L = (μ + ρ' - 1) / ρ' := rfl
          have hle_div : L ≤ μ := by
            rw [hLdef]
            apply Nat.div_le_of_le_mul
            have h1 : 1 * (μ - 1) ≤ ρ' * (μ - 1) := Nat.mul_le_mul_right _ hρ'1
            have h2 : ρ' * (μ - 1) + ρ' = ρ' * μ := by
              have : (μ - 1) + 1 = μ := by omega
              calc ρ' * (μ - 1) + ρ' = ρ' * ((μ - 1) + 1) := by ring
                _ = ρ' * μ := by rw [this]
            omega
          omega
        rw [hAQ, div_le_iff₀ (by exact_mod_cast (by omega : 0 < Q)), le_inv_mul_iff₀ (by positivity)]
        have h1 : ((L - 1 : ℕ) : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hL_le_μ
        have h2 : (2 : ℝ) * (μ : ℝ) * (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hρ'_ge
        nlinarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]
    have hterm2 : ((2 ^ (ρ' - d) - 1 : ℕ) : ℝ) / ((Q - 1 : ℕ) : ℝ) ≤ (2 ^ d : ℝ)⁻¹ := by
      have h1 : 1 ≤ 2 ^ (ρ' - d) := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
      rw [div_le_iff₀ hQ1_pos, le_inv_mul_iff₀ (by positivity)]
      have hc1 : ((2 ^ (ρ' - d) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (ρ' - d) - 1 := by
        rw [Nat.cast_sub h1]; simp
      have hc2 : ((Q - 1 : ℕ) : ℝ) = (2 : ℝ) ^ ρ' - 1 := by
        rw [Nat.cast_sub h2]; simp [Q]
      rw [hc1, hc2]
      have hpow : (2 : ℝ) ^ d * (2 : ℝ) ^ (ρ' - d) = (2 : ℝ) ^ ρ' := by
        rw [← pow_add, Nat.add_sub_of_le hdρ']
      have h2d_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.one_le_pow d 2 (by omega)
      nlinarith only [hpow, h2d_ge1]
    calc ((Finset.univ.filter fun idx : Fin (explMixNumH μ ϱ) => (M_perm idx b).1 % 2 ^ d = 0).card : ℝ) /
          (explMixNumH μ ϱ : ℝ)
        ≤ (((Q - 1) * (L - 1) + A * (2 ^ (ρ' - d) - 1) : ℕ) : ℝ) /
            (((Q - 1 : ℕ) : ℝ) * (A : ℝ)) := by
          rw [← hnumH_eq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_total) (by positivity)
      _ = ((L - 1 : ℕ) : ℝ) / (A : ℝ) + ((2 ^ (ρ' - d) - 1 : ℕ) : ℝ) / ((Q - 1 : ℕ) : ℝ) := by
          push_cast; field_simp [ne_of_gt hQ1_pos, ne_of_gt hA_posR]
      _ ≤ (2 * (r : ℝ))⁻¹ + (2 ^ d : ℝ)⁻¹ := add_le_add hterm1 hterm2
      _ = B_hit := add_comm _ _
  -- Apply `dual_poisson_Vk_Uk` + Parseval to finish BOTH `Vk` and `Uk`!
  have hVk_avg :
      (∑ idx : Fin (explMixNumH μ ϱ), Vk idx) / (explMixNumH μ ϱ : ℝ) ≤
        (1 + (2 ^ d : ℝ) / (2 * (r : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 := by
    have hsum :
        ∑ idx : Fin (explMixNumH μ ϱ), Vk idx =
          (2 ^ k : ℝ)⁻¹ *
            ∑ b ∈ Finset.univ.filter (fun b : Fin (2 ^ μ) => b.1 ≠ 0),
              (gHatNat μ g b) ^ 2 *
                ((Finset.univ.filter fun idx : Fin (explMixNumH μ ϱ) =>
                  (M_perm idx b).1 % 2 ^ d = 0).card : ℝ) := by
      have h1 : ∀ idx : Fin (explMixNumH μ ϱ),
          Vk idx = (2 ^ k : ℝ)⁻¹ *
            ∑ b ∈ Finset.univ.filter (fun b : Fin (2 ^ μ) => b.1 ≠ 0 ∧ (M_perm idx b).1 % 2 ^ d = 0),
              (gHatNat μ g b) ^ 2 := fun idx =>
        (dual_poisson_Vk_Uk (le_of_lt hk_hi) (M_perm idx) (explMixThetaPerm μ ϱ hμ hϱ idx)
          (hdual idx) g).1
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      have h2 : ∀ idx : Fin (explMixNumH μ ϱ),
          ∑ b ∈ Finset.univ.filter (fun b : Fin (2 ^ μ) => b.1 ≠ 0 ∧ (M_perm idx b).1 % 2 ^ d = 0),
            (gHatNat μ g b) ^ 2 =
          ∑ b ∈ Finset.univ.filter (fun b : Fin (2 ^ μ) => b.1 ≠ 0),
            if (M_perm idx b).1 % 2 ^ d = 0 then (gHatNat μ g b) ^ 2 else 0 := by
        intro idx
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext b; simp
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hparseval_nz :
        ∑ b ∈ Finset.univ.filter (fun b : Fin (2 ^ μ) => b.1 ≠ 0), (gHatNat μ g b) ^ 2 ≤
          (2 ^ μ : ℝ) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 := by
      rw [← parsevalNat μ g]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    have hpow : (2 ^ k : ℝ)⁻¹ * (2 ^ μ : ℝ) = (2 ^ d : ℝ) := by
      have hμk : μ = k + d := by omega
      conv_lhs => rw [hμk, pow_add]
      field_simp [h2k_ne]
    have h2dB : (2 ^ d : ℝ) * B_hit = 1 + (2 ^ d : ℝ) / (2 * (r : ℝ)) := by
      dsimp only [B_hit]
      have h2d_ne : (2 ^ d : ℝ) ≠ 0 := by positivity
      field_simp [h2d_ne]
    rw [hsum, mul_div_assoc, Finset.sum_div]
    calc (2 ^ k : ℝ)⁻¹ *
            ∑ b ∈ Finset.univ.filter (fun b : Fin (2 ^ μ) => b.1 ≠ 0),
              (gHatNat μ g b) ^ 2 *
                ((Finset.univ.filter fun idx : Fin (explMixNumH μ ϱ) =>
                  (M_perm idx b).1 % 2 ^ d = 0).card : ℝ) / (explMixNumH μ ϱ : ℝ)
        = (2 ^ k : ℝ)⁻¹ *
            ∑ b ∈ Finset.univ.filter (fun b : Fin (2 ^ μ) => b.1 ≠ 0),
              (gHatNat μ g b) ^ 2 *
                (((Finset.univ.filter fun idx : Fin (explMixNumH μ ϱ) =>
                  (M_perm idx b).1 % 2 ^ d = 0).card : ℝ) / (explMixNumH μ ϱ : ℝ)) := by
          congr 1; refine Finset.sum_congr rfl fun b _ => mul_div_assoc _ _ _
      _ ≤ (2 ^ k : ℝ)⁻¹ *
            ∑ b ∈ Finset.univ.filter (fun b : Fin (2 ^ μ) => b.1 ≠ 0),
              (gHatNat μ g b) ^ 2 * B_hit := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left
            (hhit b (Finset.mem_filter.mp hb).2) (sq_nonneg _)
      _ = (2 ^ k : ℝ)⁻¹ *
            (∑ b ∈ Finset.univ.filter (fun b : Fin (2 ^ μ) => b.1 ≠ 0), (gHatNat μ g b) ^ 2) *
            B_hit := by rw [← Finset.sum_mul, mul_assoc]
      _ ≤ (2 ^ k : ℝ)⁻¹ * ((2 ^ μ : ℝ) * ∑ x : Fin (2 ^ μ), (g x) ^ 2) * B_hit := by
          apply mul_le_mul_of_nonneg_right _ hB_nonneg
          exact mul_le_mul_of_nonneg_left hparseval_nz (by positivity)
      _ = (2 ^ d : ℝ) * B_hit * ∑ x : Fin (2 ^ μ), (g x) ^ 2 := by
          rw [← mul_assoc, hpow]; ring
      _ = (1 + (2 ^ d : ℝ) / (2 * (r : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 := by rw [h2dB]
  refine ⟨hVk_avg, ?_⟩
  have hUk_eq : ∀ idx : Fin (explMixNumH μ ϱ),
      Uk idx = (2 ^ k : ℝ)⁻¹ * (∑ x : Fin (2 ^ μ), g x) ^ 2 + Vk idx - ∑ x : Fin (2 ^ μ), (g x) ^ 2 :=
    fun idx =>
      (dual_poisson_Vk_Uk (le_of_lt hk_hi) (M_perm idx) (explMixThetaPerm μ ϱ hμ hϱ idx)
        (hdual idx) g).2
  have hUk_avg :
      (∑ idx : Fin (explMixNumH μ ϱ), Uk idx) / (explMixNumH μ ϱ : ℝ) =
        (2 ^ k : ℝ)⁻¹ * (∑ x : Fin (2 ^ μ), g x) ^ 2 +
          (∑ idx : Fin (explMixNumH μ ϱ), Vk idx) / (explMixNumH μ ϱ : ℝ) -
          ∑ x : Fin (2 ^ μ), (g x) ^ 2 := by
    simp_rw [hUk_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    field_simp [hnumH_ne]
  rw [hUk_avg]
  linarith only [hVk_avg]


/-! ## Bridge from `Nat.rec` / `List.find?` definitions to `SimpleOmega94.halving_mixing` -/

private lemma polyMulLoop_eq_rec (a b n acc : ℕ) :
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
      (fun n ih acc => ih (if Nat.testBit a n then acc ^^^ (b <<< n) else acc)) n acc =
    polyMulLoop a b n acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => exact ih _

private lemma polyRemLoop_eq_rec (b step a : ℕ) :
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => a)
      (fun step ih a =>
        let db := Nat.log 2 b
        ih (if Nat.testBit a (db + step) then a ^^^ (b <<< step) else a)) step a =
    polyRemLoop b step a := by
  induction step generalizing a with
  | zero => rfl
  | succ step ih => exact ih _

private lemma bitParity_eq_rec (n m : ℕ) :
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun n ih m => xor (ih m) (Nat.testBit m n)) n m =
    bitParity n m := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitParity, ih]

private lemma polyPowModBits_eq_rec (P α m : ℕ) :
    Nat.rec 1 (fun _ ih => polyMulModBits P ih α) m = polyPowModBits P α m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [polyPowModBits, ih]

private def irredPolyComp (d : ℕ) : ℕ :=
  match (List.range (2 ^ d)).find? (fun c => isIrredPolyBits d (2 ^ d + c)) with
  | some c => 2 ^ d + c
  | none => 0

private lemma irredPolyComp_eq_firstIrredPoly (d : ℕ) (hd : 1 ≤ d) :
    irredPolyComp d = firstIrredPoly d hd := by
  unfold irredPolyComp
  have hspec := firstIrredPoly_spec d hd
  have hbds := firstIrredPoly_bounds d hd
  have hmin : ∀ Q < firstIrredPoly d hd, isIrredPolyBits d Q = false := fun Q hQ => by
    by_contra hne
    have ht : isIrredPolyBits d Q = true := Bool.eq_true_of_not_eq_false hne
    have hle := Nat.find_min' (exists_irredPolyBits d hd) ht
    change firstIrredPoly d hd ≤ Q at hle
    omega
  cases hfind : (List.range (2 ^ d)).find? (fun c => isIrredPolyBits d (2 ^ d + c)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind (firstIrredPoly d hd - 2 ^ d)
      (List.mem_range.mpr (by rw [pow_succ] at hbds; omega))
    rw [Nat.add_sub_of_le hbds.1, hspec] at hnone
    exact absurd rfl hnone
  | some c =>
    have hc_true : isIrredPolyBits d (2 ^ d + c) = true :=
      List.find?_some (p := fun c => isIrredPolyBits d (2 ^ d + c)) hfind
    have hge : firstIrredPoly d hd ≤ 2 ^ d + c :=
      Nat.find_min' (exists_irredPolyBits d hd) hc_true
    by_cases hlt : firstIrredPoly d hd < 2 ^ d + c
    · have hbf := List.find?_eq_some_iff_append.mp hfind
      rcases hbf with ⟨_, xs, ys, hcat, hxs⟩
      have hlen : xs.length = c := by
        have hlt' : xs.length < (List.range (2 ^ d)).length := by
          have := congrArg List.length hcat
          simp only [List.length_append, List.length_cons, List.length_range] at this ⊢
          omega
        have hget := congrArg (fun l => l[xs.length]?) hcat
        rw [List.getElem?_range (by simpa [List.length_range] using hlt')] at hget
        simp at hget
        exact hget
      have hlt_xs : firstIrredPoly d hd - 2 ^ d < xs.length := by omega
      have hget := congrArg (fun l => l[firstIrredPoly d hd - 2 ^ d]?) hcat
      rw [List.getElem?_range (by rw [pow_succ] at hbds; omega),
        List.getElem?_append_left hlt_xs] at hget
      have hmem_xs : firstIrredPoly d hd - 2 ^ d ∈ xs := List.mem_of_getElem? hget.symm
      have hf := hxs (firstIrredPoly d hd - 2 ^ d) hmem_xs
      rw [Nat.add_sub_of_le hbds.1, hspec] at hf
      simp at hf
    · change 2 ^ d + c = firstIrredPoly d hd; omega

end SimpleOmega94.HalvingMixing

open SimpleOmega94 SimpleOmega94.HalvingMixing in
theorem solution :
    let polyMulLoop (a b : ℕ) : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc) fun n ih acc =>
        ih (if Nat.testBit a n then acc ^^^ (b <<< n) else acc)
    let polyMulBits (a b : ℕ) : ℕ :=
      polyMulLoop a b (Nat.log 2 a + 1) 0
    let polyRemLoop (b : ℕ) : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => a) fun step ih a =>
        let db := Nat.log 2 b
        ih (if Nat.testBit a (db + step) then a ^^^ (b <<< step) else a)
    let polyRemBits (a b : ℕ) : ℕ :=
      if b = 0 then a else polyRemLoop b (Nat.log 2 a + 1 - Nat.log 2 b) a
    let polyMulModBits (P a b : ℕ) : ℕ :=
      polyRemBits (polyMulBits a b) P
    let isIrredPolyBits (d P : ℕ) : Bool :=
      decide (2 ^ d ≤ P ∧ P < 2 ^ (d + 1)) &&
        (List.range (2 ^ (d / 2 + 1))).all
          (fun Q => if Q < 2 then true else decide (polyRemBits P Q ≠ 0))
    let irredPoly (d : ℕ) : ℕ :=
      match (List.range (2 ^ d)).find? (fun c => isIrredPolyBits d (2 ^ d + c)) with
      | some c => 2 ^ d + c
      | none => 0
    let bitParity : ℕ → ℕ → Bool :=
      Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) fun n ih m =>
        xor (ih m) (Nat.testBit m n)
    let polyMulTransBits (d P c z : ℕ) : ℕ :=
      ∑ k ∈ Finset.range d,
        if bitParity d (polyMulModBits P c (1 <<< k) &&& z) then 2 ^ k else 0
    let polyPowModBits (P α : ℕ) : ℕ → ℕ :=
      Nat.rec 1 fun _ ih => polyMulModBits P ih α
    let mixTheta (μ ρ' P L v α x : ℕ) : ℕ :=
      let x0 := x % 2 ^ ρ'
      let y0 := polyMulTransBits ρ' P v x0
      let yHi :=
        (List.range (L - 1)).foldl
          (fun acc m' =>
            let m := m' + 1
            let shift := m * ρ'
            let mask := polyMulTransBits ρ' P (polyPowModBits P α m) x0
            acc ^^^ (mask <<< shift)) ((x >>> ρ') <<< ρ')
      (yHi ^^^ y0) % 2 ^ μ
    let affineColor (ϱ φ : ℕ) (b₀ : Bool) (i : ℕ) : Bool :=
      xor (bitParity ϱ (φ &&& i)) b₀
    let affineSign (ϱ φ : ℕ) (b₀ : Bool) (i : ℕ) : ℝ :=
      if affineColor ϱ φ b₀ i then 1 else -1
    let explMixRhoPrime (μ ϱ : ℕ) : ℕ :=
      min μ (Nat.clog 2 (2 * μ * 2 ^ ϱ))
    let explMixL (μ ϱ : ℕ) : ℕ :=
      let ρ' := explMixRhoPrime μ ϱ
      (μ + ρ' - 1) / ρ'
    let explMixNumH (μ ϱ : ℕ) : ℕ :=
      let Q := 2 ^ explMixRhoPrime μ ϱ
      let L := explMixL μ ϱ
      (Q - 1) * (if L = 1 then 1 else Q)
    let mixThetaIdx (μ ϱ idx x : ℕ) : ℕ :=
      let ρ' := explMixRhoPrime μ ϱ
      let L := explMixL μ ϱ
      let Q := 2 ^ ρ'
      let P := irredPoly ρ'
      let A := if L = 1 then 1 else Q
      let v := idx / A + 1
      let α := idx % A
      mixTheta μ ρ' P L v α x
    (∀ d : ℕ, 1 ≤ d →
      2 ^ d ≤ irredPoly d ∧ irredPoly d < 2 ^ (d + 1) ∧
      isIrredPolyBits d (irredPoly d) = true ∧
      ∀ Q : ℕ, 2 ^ d ≤ Q → Q < irredPoly d → isIrredPolyBits d Q = false) ∧
    (∀ (ϱ : ℕ), 1 ≤ ϱ →
      (∀ (α : Fin (2 ^ ϱ - 1)) (i : Fin (2 ^ ϱ)),
        polyMulModBits (irredPoly ϱ) (α.1 + 1) i.1 < 2 ^ ϱ) ∧
      (∀ (α : Fin (2 ^ ϱ - 1)) (i₁ i₂ : Fin (2 ^ ϱ)),
        polyMulModBits (irredPoly ϱ) (α.1 + 1) (i₁.1 ^^^ i₂.1) =
          polyMulModBits (irredPoly ϱ) (α.1 + 1) i₁.1 ^^^
          polyMulModBits (irredPoly ϱ) (α.1 + 1) i₂.1) ∧
      (∀ (α : Fin (2 ^ ϱ - 1)),
        Function.Bijective fun i : Fin (2 ^ ϱ) =>
          (⟨polyMulModBits (irredPoly ϱ) (α.1 + 1) i.1 % 2 ^ ϱ,
            Nat.mod_lt _ (Nat.two_pow_pos ϱ)⟩ : Fin (2 ^ ϱ))) ∧
      (∀ (j : ℕ), j ≤ ϱ → ∀ (i₁ i₂ : Fin (2 ^ ϱ)), i₁ ≠ i₂ →
        ((Finset.univ.filter fun α : Fin (2 ^ ϱ - 1) =>
          polyMulModBits (irredPoly ϱ) (α.1 + 1) i₁.1 >>> (ϱ - j) =
          polyMulModBits (irredPoly ϱ) (α.1 + 1) i₂.1 >>> (ϱ - j)).card : ℝ) /
          ((2 ^ ϱ - 1 : ℕ) : ℝ) ≤ (2 ^ j : ℝ)⁻¹)) ∧
    (∀ (ϱ : ℕ), 1 ≤ ϱ →
      (∀ (w : Fin (2 ^ ϱ) → ℝ),
        (∑ φ : Fin (2 ^ ϱ), ∑ b₀ : Bool,
          (∑ i : Fin (2 ^ ϱ), w i * affineSign ϱ φ.1 b₀ i.1) ^ 2) /
          ((2 * 2 ^ ϱ : ℕ) : ℝ) = ∑ i : Fin (2 ^ ϱ), (w i) ^ 2) ∧
      (∀ (i τ : ℕ), i < 2 ^ ϱ → τ < 2 ^ ϱ →
        (1 / 4 : ℝ) ≤
          ((Finset.univ.filter fun pb : Fin (2 ^ ϱ) × Bool =>
            bitParity ϱ (pb.1.1 &&& τ) = false ∧
            affineColor ϱ pb.1.1 pb.2 i = true).card : ℝ) /
          ((2 * 2 ^ ϱ : ℕ) : ℝ))) ∧
    (∀ (μ ϱ : ℕ), 1 ≤ μ → 1 ≤ ϱ → ϱ ≤ μ →
      1 ≤ explMixNumH μ ϱ ∧ explMixNumH μ ϱ ≤ 16 * μ ^ 2 * (2 ^ ϱ) ^ 2 ∧
      (∀ (idx : Fin (explMixNumH μ ϱ)) (x : Fin (2 ^ μ)),
        mixThetaIdx μ ϱ idx.1 x.1 < 2 ^ μ) ∧
      (∀ (idx : Fin (explMixNumH μ ϱ)) (x y : Fin (2 ^ μ)),
        mixThetaIdx μ ϱ idx.1 (x.1 ^^^ y.1) =
          mixThetaIdx μ ϱ idx.1 x.1 ^^^ mixThetaIdx μ ϱ idx.1 y.1) ∧
      (∀ (idx : Fin (explMixNumH μ ϱ)),
        Function.Bijective fun x : Fin (2 ^ μ) =>
          (⟨mixThetaIdx μ ϱ idx.1 x.1 % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos μ)⟩ : Fin (2 ^ μ))) ∧
      (∀ (g : Fin (2 ^ μ) → ℝ) (k : ℕ), μ - ϱ ≤ k → k < μ →
        let d : ℕ := μ - k
        let Vk (idx : Fin (explMixNumH μ ϱ)) : ℝ :=
          ∑ y : Fin (2 ^ k),
            ((∑ x ∈ Finset.univ.filter
                (fun x : Fin (2 ^ μ) => mixThetaIdx μ ϱ idx.1 x.1 >>> d = y.1), g x) -
              ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), g x) ^ 2
        let Uk (idx : Fin (explMixNumH μ ϱ)) : ℝ :=
          ∑ y : Fin (2 ^ k),
            ∑ x ∈ Finset.univ.filter
              (fun x : Fin (2 ^ μ) => mixThetaIdx μ ϱ idx.1 x.1 >>> d = y.1),
              ∑ x' ∈ (Finset.univ.filter
                (fun x' : Fin (2 ^ μ) => mixThetaIdx μ ϱ idx.1 x'.1 >>> d = y.1)).erase x,
                g x * g x'
        (∑ idx : Fin (explMixNumH μ ϱ), Vk idx) / (explMixNumH μ ϱ : ℝ) ≤
          (1 + (2 ^ d : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 ∧
        (∑ idx : Fin (explMixNumH μ ϱ), Uk idx) / (explMixNumH μ ϱ : ℝ) ≤
          ((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2 +
            ((2 ^ d : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2)) := by
  intro polyMulLoopL polyMulBitsL polyRemLoopL polyRemBitsL polyMulModBitsL
    isIrredPolyBitsL irredPolyL bitParityL polyMulTransBitsL polyPowModBitsL
    mixThetaL affineColorL affineSignL explMixRhoPrimeL explMixLL explMixNumHL mixThetaIdxL
  have hmul : ∀ a b, polyMulBitsL a b = HalvingMixing.polyMulBits a b := fun a b => by
    dsimp only [polyMulBitsL, polyMulLoopL, HalvingMixing.polyMulBits]
    exact polyMulLoop_eq_rec a b (Nat.log 2 a + 1) 0
  have hrem : ∀ a b, polyRemBitsL a b = HalvingMixing.polyRemBits a b := fun a b => by
    dsimp only [polyRemBitsL, HalvingMixing.polyRemBits]
    split_ifs
    · rfl
    · exact polyRemLoop_eq_rec b _ a
  have hmulMod : ∀ P a b, polyMulModBitsL P a b = HalvingMixing.polyMulModBits P a b := fun P a b => by
    dsimp only [polyMulModBitsL, HalvingMixing.polyMulModBits]; rw [hmul, hrem]
  have hirredTest : ∀ d P, isIrredPolyBitsL d P = HalvingMixing.isIrredPolyBits d P := fun d P => by
    dsimp only [isIrredPolyBitsL, HalvingMixing.isIrredPolyBits]
    congr 1; congr 1; funext Q; split_ifs <;> simp [hrem]
  have hirred : ∀ d, irredPolyL d = irredPolyComp d := fun d => by
    dsimp only [irredPolyL, irredPolyComp]
    have hfn : (fun c => isIrredPolyBitsL d (2 ^ d + c)) =
        (fun c => HalvingMixing.isIrredPolyBits d (2 ^ d + c)) := by
      funext c; exact hirredTest d (2 ^ d + c)
    rw [hfn]
  have hpar : ∀ n m, bitParityL n m = HalvingMixing.bitParity n m := bitParity_eq_rec
  have htrans : ∀ d P c z, polyMulTransBitsL d P c z = HalvingMixing.polyMulTransBits d P c z := by
    intro d P c z
    dsimp only [polyMulTransBitsL, HalvingMixing.polyMulTransBits]
    refine Finset.sum_congr rfl fun k _ => by rw [hpar, hmulMod]
  have hpow : ∀ P α m, polyPowModBitsL P α m = HalvingMixing.polyPowModBits P α m := by
    intro P α m
    have hfun : (fun (_ : ℕ) ih => polyMulModBitsL P ih α) =
        (fun (_ : ℕ) ih => HalvingMixing.polyMulModBits P ih α) := by
      funext _ ih; exact hmulMod P ih α
    dsimp only [polyPowModBitsL]; rw [hfun]; exact polyPowModBits_eq_rec P α m
  have hmix : ∀ μ ρ' P L v α x,
      mixThetaL μ ρ' P L v α x = HalvingMixing.mixTheta μ ρ' P L v α x := by
    intro μ ρ' P L v α x
    dsimp only [mixThetaL, HalvingMixing.mixTheta]
    simp only [htrans, hpow]
  have hmixIdx : ∀ μ ϱ (hμ : 1 ≤ μ) (hϱ : ϱ ≤ μ) (idx : Fin (explMixNumHL μ ϱ)) (x : Fin (2 ^ μ)),
      mixThetaIdxL μ ϱ idx.1 x.1 = (HalvingMixing.explMixThetaPerm μ ϱ hμ hϱ idx x).1 := by
    intro μ ϱ hμ hϱ idx x
    have hρ'1 : 1 ≤ HalvingMixing.explMixRhoPrime μ ϱ := by
      unfold HalvingMixing.explMixRhoPrime
      have h2 : 2 ≤ 2 * μ * 2 ^ ϱ := by
        have : 1 ≤ 2 ^ ϱ := Nat.one_le_pow _ _ (by omega); nlinarith
      have hclog : 1 ≤ Nat.clog 2 (2 * μ * 2 ^ ϱ) := by
        by_contra h0; push Not at h0
        have hc0 : Nat.clog 2 (2 * μ * 2 ^ ϱ) = 0 := by omega
        have hle := Nat.le_pow_clog (b := 2) (by omega) (2 * μ * 2 ^ ϱ)
        rw [hc0, pow_zero] at hle; omega
      exact le_min hμ hclog
    change mixThetaL μ (HalvingMixing.explMixRhoPrime μ ϱ)
      (irredPolyL (HalvingMixing.explMixRhoPrime μ ϱ)) (HalvingMixing.explMixL μ ϱ)
      (idx.1 / (if HalvingMixing.explMixL μ ϱ = 1 then 1 else 2 ^ HalvingMixing.explMixRhoPrime μ ϱ) + 1)
      (idx.1 % (if HalvingMixing.explMixL μ ϱ = 1 then 1 else 2 ^ HalvingMixing.explMixRhoPrime μ ϱ))
      x.1 =
      HalvingMixing.mixTheta μ (HalvingMixing.explMixRhoPrime μ ϱ)
        (firstIrredPoly (HalvingMixing.explMixRhoPrime μ ϱ) hρ'1) (HalvingMixing.explMixL μ ϱ)
        (idx.1 / (if HalvingMixing.explMixL μ ϱ = 1 then 1 else 2 ^ HalvingMixing.explMixRhoPrime μ ϱ) + 1)
        (idx.1 % (if HalvingMixing.explMixL μ ϱ = 1 then 1 else 2 ^ HalvingMixing.explMixRhoPrime μ ϱ))
        x.1
    rw [hmix, hirred, irredPolyComp_eq_firstIrredPoly _ hρ'1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [hirred, irredPolyComp_eq_firstIrredPoly d hd, hirredTest]
    refine ⟨(firstIrredPoly_bounds d hd).1, (firstIrredPoly_bounds d hd).2.1,
      firstIrredPoly_spec d hd, fun Q _ hQ => ?_⟩
    rw [hirredTest]
    by_contra hne
    have ht := Bool.eq_true_of_not_eq_false hne
    have hle : firstIrredPoly d hd ≤ Q := Nat.find_min' (exists_irredPolyBits d hd) ht
    omega
  · intro ϱ hϱ
    have hP : irredPolyL ϱ = firstIrredPoly ϱ hϱ := by
      rw [hirred, irredPolyComp_eq_firstIrredPoly ϱ hϱ]
    refine ⟨fun α i => by rw [hmulMod, hP]; exact polyMulModBits_lt ϱ hϱ _ _,
      fun α i₁ i₂ => by simp only [hmulMod, hP]; exact polyMulModBits_xor_right ϱ hϱ _ _ _,
      fun α => ?_,
      fun j hj i₁ i₂ hne => ?_⟩
    · have hfn : (fun i : Fin (2 ^ ϱ) =>
          (⟨polyMulModBitsL (irredPolyL ϱ) (α.1 + 1) i.1 % 2 ^ ϱ, Nat.mod_lt _ (Nat.two_pow_pos ϱ)⟩ : Fin (2 ^ ϱ))) =
          fun i => alphaPerm ϱ hϱ α i := by
        funext i; ext; simp only [hmulMod, hP, alphaPerm, Equiv.coe_fn_mk]
        exact Nat.mod_eq_of_lt (polyMulModBits_lt ϱ hϱ _ _)
      rw [hfn]; exact (alphaPerm ϱ hϱ α).bijective
    · have hpr := prob_alphaPerm_same_interval ϱ hϱ j hj i₁ i₂ hne
      have hfeq :
          (Finset.univ.filter fun α : Fin (2 ^ ϱ - 1) =>
            polyMulModBitsL (irredPolyL ϱ) (α.1 + 1) i₁.1 >>> (ϱ - j) =
            polyMulModBitsL (irredPolyL ϱ) (α.1 + 1) i₂.1 >>> (ϱ - j)) =
          (Finset.univ.filter fun α : Fin (2 ^ ϱ - 1) =>
            (alphaPerm ϱ hϱ α i₁).1 >>> (ϱ - j) = (alphaPerm ϱ hϱ α i₂).1 >>> (ϱ - j)) := by
        ext α
        rw [Finset.mem_filter, Finset.mem_filter]
        simp [hmulMod, hP, alphaPerm]
      rw [hfeq]; exact hpr
  · intro ϱ hϱ
    have hcol : ∀ φ b₀ i, affineColorL ϱ φ b₀ i = HalvingMixing.affineColor ϱ φ b₀ i := by
      intro φ b₀ i; dsimp only [affineColorL, HalvingMixing.affineColor]; rw [hpar]
    have hsig : ∀ φ b₀ i, affineSignL ϱ φ b₀ i = HalvingMixing.affineSign ϱ φ b₀ i := by
      intro φ b₀ i; dsimp only [affineSignL, HalvingMixing.affineSign]; rw [hcol]
    refine ⟨fun w => ?_,
      fun i τ hi hτ => by simp only [hpar, hcol]; exact prob_straight_thick ϱ hϱ hi hτ⟩
    have h := avg_sq_affineGap ϱ hϱ w
    rw [Fintype.sum_prod_type] at h
    simpa only [hsig, mul_comm] using h
  · intro μ ϱ hμ hϱ1 hϱμ
    have hbds := explMixNumH_bounds μ ϱ hμ hϱμ
    refine ⟨hbds.1, hbds.2.2,
      fun idx x => by rw [hmixIdx μ ϱ hμ hϱμ idx x]; exact (explMixThetaPerm μ ϱ hμ hϱμ idx x).2,
      fun idx x y => by
        have h1 := hmixIdx μ ϱ hμ hϱμ idx ⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow x.2 y.2⟩
        rw [h1, hmixIdx μ ϱ hμ hϱμ idx x, hmixIdx μ ϱ hμ hϱμ idx y]
        exact explMixThetaPerm_xor μ ϱ hμ hϱμ idx x y,
      fun idx => ?_,
      fun g k hk_lo hk_hi => ?_⟩
    · have hfn : (fun x : Fin (2 ^ μ) =>
          (⟨mixThetaIdxL μ ϱ idx.1 x.1 % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos μ)⟩ : Fin (2 ^ μ))) =
          fun x => explMixThetaPerm μ ϱ hμ hϱμ idx x := by
        funext x; ext; rw [hmixIdx μ ϱ hμ hϱμ idx x]
        exact Nat.mod_eq_of_lt (explMixThetaPerm μ ϱ hμ hϱμ idx x).2
      rw [hfn]; exact (explMixThetaPerm μ ϱ hμ hϱμ idx).bijective
    · have hEB := explMix_bounds μ ϱ hμ hϱμ g k hk_lo hk_hi
      simp only [hmixIdx μ ϱ hμ hϱμ]
      constructor
      · have h1 := hEB.1
        dsimp only at h1
        have hcast : ((2 ^ ϱ : ℕ) : ℝ) = (2 : ℝ) ^ ϱ := by push_cast; rfl
        rw [hcast] at h1
        convert h1 using 2
        · refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun y _ => ?_
          rw [div_eq_inv_mul]
        · rfl
      · have hUk_eq : ∀ idx : Fin (explMixNumHL μ ϱ),
            (∑ y : Fin (2 ^ k),
              ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                (explMixThetaPerm μ ϱ hμ hϱμ idx x).1 >>> (μ - k) = y.1),
                ∑ x' ∈ (Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
                  (explMixThetaPerm μ ϱ hμ hϱμ idx x').1 >>> (μ - k) = y.1)).erase x,
                  g x * g x') =
            (∑ y : Fin (2 ^ k),
              (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                (explMixThetaPerm μ ϱ hμ hϱμ idx x).1 >>> (μ - k) = y.1), g x) ^ 2) -
              ∑ x : Fin (2 ^ μ), (g x) ^ 2 := by
          intro idx
          have hpart : ∑ y : Fin (2 ^ k),
              ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                (explMixThetaPerm μ ϱ hμ hϱμ idx x).1 >>> (μ - k) = y.1), (g x) ^ 2 =
              ∑ x : Fin (2 ^ μ), (g x) ^ 2 := by
            have hmap : ∀ x : Fin (2 ^ μ),
                (explMixThetaPerm μ ϱ hμ hϱμ idx x).1 >>> (μ - k) < 2 ^ k := fun x => by
              rw [Nat.shiftRight_eq_div_pow]
              have hpow : 2 ^ μ = 2 ^ (μ - k) * 2 ^ k := by
                rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk_hi)]
              exact Nat.div_lt_of_lt_mul (by linarith [(explMixThetaPerm μ ϱ hμ hϱμ idx x).2])
            rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := fun x : Fin (2 ^ μ) =>
                (⟨(explMixThetaPerm μ ϱ hμ hϱμ idx x).1 >>> (μ - k), hmap x⟩ : Fin (2 ^ k)))
              (f := fun x => (g x) ^ 2) (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr ?_ (fun _ _ => rfl)
            ext x; simp [Fin.ext_iff]
          rw [← hpart, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          set B := Finset.univ.filter (fun x : Fin (2 ^ μ) =>
            (explMixThetaPerm μ ϱ hμ hϱμ idx x).1 >>> (μ - k) = y.1)
          have hsq : (∑ x ∈ B, g x) ^ 2 =
              (∑ x ∈ B, (g x) ^ 2) + ∑ x ∈ B, ∑ x' ∈ B.erase x, g x * g x' := by
            rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [← Finset.add_sum_erase B (fun x' => g x * g x') hx, sq]
          linarith
        simp_rw [hUk_eq]
        have h2 := hEB.2
        dsimp only at h2
        have hcast : ((2 ^ ϱ : ℕ) : ℝ) = (2 : ℝ) ^ ϱ := by push_cast; rfl
        rw [hcast] at h2
        exact h2
