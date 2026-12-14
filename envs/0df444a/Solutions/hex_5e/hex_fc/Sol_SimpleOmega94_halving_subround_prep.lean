-- Prove2me | solution 1 for SimpleOmega94.halving_subround_prep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T17:01:01.289352+00:00
-- url     : https://prove2.me/submissions/e1e17784-9420-447f-a640-8b53ea627d56

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_77.hex_89.Thm_SimpleOmega94_halving_mixing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.HalvingSubroundPrep

/-! ## Section 1: Pure Bitwise, Colony-Slot, and Relative-Code Helpers -/

private def xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (y i)

private def natToBits {n : ℕ} (m : ℕ) : Fin n → Bool :=
  fun i => Nat.testBit m i.1

private def bitParity : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) fun n ih m =>
    xor (ih m) (Nat.testBit m n)

private def affineColor (ϱ φ : ℕ) (b₀ : Bool) (i : ℕ) : Bool :=
  xor (bitParity ϱ (φ &&& i)) b₀

private def affineSign (ϱ φ : ℕ) (b₀ : Bool) (i : ℕ) : ℝ :=
  if affineColor ϱ φ b₀ i then 1 else -1

private def edgeStep (Δ D_full : ℕ) (isTeth : Bool) : ℕ :=
  if isTeth then 64 * Nat.clog 2 (2 * D_full) else 64 * Nat.clog 2 (2 * Δ)

private def K_rc (sMax : ℕ) : ℕ := sMax + 1 + 2 ^ (sMax + 1)

private def colSlot (j p : ℕ) : ℕ := 2 ^ j - 1 + p

private def depthOfSlot (sl : ℕ) : ℕ := Nat.log 2 (sl + 1)

private def prefixOfSlot (sl : ℕ) : ℕ := sl + 1 - 2 ^ Nat.log 2 (sl + 1)

private def applyRelCode (ϱ sMax j₁ p₁ τ_lo rc : ℕ) : Option (ℕ × ℕ) :=
  if rc ≤ sMax then
    if rc ≤ j₁ then
      some (j₁ - rc, (p₁ ^^^ (τ_lo >>> (ϱ - j₁))) >>> rc)
    else none
  else
    let m := rc - (sMax + 1) + 2
    let d := Nat.log 2 m
    let q := m - 2 ^ d
    if 1 ≤ d ∧ d ≤ sMax ∧ j₁ + d ≤ ϱ then
      let j₂ := j₁ + d
      some (j₂, ((p₁ <<< d) ^^^ q) ^^^ (τ_lo >>> (ϱ - j₂)))
    else none

private def relCodeOf (ϱ sMax j₁ j₂ p₂ τ_lo : ℕ) : ℕ :=
  if j₂ ≤ j₁ then j₁ - j₂
  else
    let d := j₂ - j₁
    let q := (p₂ ^^^ (τ_lo >>> (ϱ - j₂))) % 2 ^ d
    (sMax + 1) + (2 ^ d + q - 2)

private lemma bitsToNat_natToBits {n m : ℕ} (hm : m < 2 ^ n) :
    bitsToNat (natToBits (n := n) m) = m := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    have : m = 0 := by omega
    subst this; simp [bitsToNat]
  | succ n ih =>
    unfold bitsToNat natToBits
    rw [Fin.sum_univ_castSucc]
    have hdiv : m / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at hm; exact hm)
    have hmod : m % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    have hlo : (∑ i : Fin n, if Nat.testBit m i.1 then 2 ^ i.1 else 0) = m % 2 ^ n := by
      have htb : ∀ i : Fin n, Nat.testBit m i.1 = Nat.testBit (m % 2 ^ n) i.1 := fun i => by
        rw [Nat.testBit_mod_two_pow, decide_eq_true i.2, Bool.true_and]
      simp_rw [htb]
      exact ih hmod
    have hhi : (if Nat.testBit m n then 2 ^ n else 0) = (m / 2 ^ n) * 2 ^ n := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hcases : m / 2 ^ n = 0 ∨ m / 2 ^ n = 1 := by
        generalize hq : m / 2 ^ n = q at hdiv ⊢; omega
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hlo, hhi]
    have hdm := Nat.div_add_mod m (2 ^ n)
    linarith

private lemma natToBits_bitsToNat {n : ℕ} (x : Fin n → Bool) :
    natToBits (bitsToNat x) = x := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    have hsplit : bitsToNat x = bitsToNat (fun j : Fin n => x j.castSucc) +
        (if x (Fin.last n) then 2 ^ n else 0) := by
      unfold bitsToNat; rw [Fin.sum_univ_castSucc]; rfl
    have hlt : bitsToNat (fun j : Fin n => x j.castSucc) < 2 ^ n := bitsToNat_lt _
    unfold natToBits
    rw [hsplit]
    by_cases hi : i.1 < n
    · have htb : Nat.testBit (bitsToNat (fun j : Fin n => x j.castSucc) +
          (if x (Fin.last n) then 2 ^ n else 0)) i.1 =
          Nat.testBit (bitsToNat (fun j : Fin n => x j.castSucc)) i.1 := by
        cases hlast : x (Fin.last n)
        · simp
        · simp only [↓reduceIte]
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ n = 2 ^ i.1 * 2 ^ (n - i.1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.1)]
          have heven : 2 ^ (n - i.1) = 2 * 2 ^ (n - i.1 - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [heven, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
      rw [htb]
      have hih := congrFun (ih (fun j : Fin n => x j.castSucc)) ⟨i.1, hi⟩
      have hfi : (⟨i.1, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
      exact hih.trans (congrArg x hfi)
    · have hil : i = Fin.last n := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
      subst hil
      simp only [Fin.val_last]
      cases hlast : x (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Nat.testBit_lt_two_pow hlt
      · simp only [↓reduceIte]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (Nat.two_pow_pos n),
            Nat.div_eq_of_lt hlt, zero_add]
        rfl

private lemma bitsToNat_xorVec {n : ℕ} (x y : Fin n → Bool) :
    bitsToNat (xorVec x y) = bitsToNat x ^^^ bitsToNat y := by
  have hlt : bitsToNat x ^^^ bitsToNat y < 2 ^ n := Nat.xor_lt_two_pow (bitsToNat_lt x) (bitsToNat_lt y)
  rw [← bitsToNat_natToBits hlt]
  congr 1; funext i
  simp only [natToBits, xorVec, Nat.testBit_xor]
  rw [show Nat.testBit (bitsToNat x) i.1 = x i from congrFun (natToBits_bitsToNat x) i,
      show Nat.testBit (bitsToNat y) i.1 = y i from congrFun (natToBits_bitsToNat y) i]

private lemma testBit_xor_comm_nat {a b : ℕ} : a ^^^ b = b ^^^ a := Nat.xor_comm a b

private lemma colSlot_lt {ϱ j p : ℕ} (hj : j ≤ ϱ) (hp : p < 2 ^ j) :
    colSlot j p < 2 * 2 ^ ϱ - 1 := by
  unfold colSlot
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have h2 : 2 ^ j ≤ 2 ^ ϱ := Nat.pow_le_pow_right (by omega) hj
  omega

private lemma colSlot_lt_two_mul {ϱ j p : ℕ} (hj : j ≤ ϱ) (hp : p < 2 ^ j) :
    colSlot j p < 2 * 2 ^ ϱ := by
  have h := colSlot_lt hj hp
  have := Nat.two_pow_pos ϱ
  omega

private lemma depthOfSlot_colSlot {j p : ℕ} (hp : p < 2 ^ j) :
    depthOfSlot (colSlot j p) = j := by
  unfold depthOfSlot colSlot
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have heq : 2 ^ j - 1 + p + 1 = 2 ^ j + p := by omega
  rw [heq]
  exact Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩) |>.mpr ⟨by omega, by rw [pow_succ']; omega⟩

private lemma prefixOfSlot_colSlot {j p : ℕ} (hp : p < 2 ^ j) :
    prefixOfSlot (colSlot j p) = p := by
  unfold prefixOfSlot
  have hd : Nat.log 2 (colSlot j p + 1) = j := depthOfSlot_colSlot hp
  rw [hd]; unfold colSlot
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  omega

private lemma colSlot_inj {j₁ p₁ j₂ p₂ : ℕ} (hp₁ : p₁ < 2 ^ j₁) (hp₂ : p₂ < 2 ^ j₂)
    (heq : colSlot j₁ p₁ = colSlot j₂ p₂) : j₁ = j₂ ∧ p₁ = p₂ := by
  have hj := congrArg depthOfSlot heq
  rw [depthOfSlot_colSlot hp₁, depthOfSlot_colSlot hp₂] at hj
  have hp := congrArg prefixOfSlot heq
  rw [prefixOfSlot_colSlot hp₁, prefixOfSlot_colSlot hp₂] at hp
  exact ⟨hj, hp⟩

private lemma shiftRight_xor_eq (a b k : ℕ) : (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_shiftRight, Nat.testBit_xor]

private lemma shiftRight_add_eq (a m n : ℕ) : (a >>> m) >>> n = a >>> (m + n) :=
  (Nat.shiftRight_add a m n).symm

private lemma shiftLeft_xor_mod_eq (a d : ℕ) : ((a >>> d) <<< d) ^^^ (a % 2 ^ d) = a := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  by_cases hk : k < d
  · simp [hk, show ¬(d ≤ k) by omega]
  · simp only [hk, decide_false, Bool.false_and, Bool.xor_false, ge_iff_le,
      show d ≤ k by omega, decide_true, Bool.true_and, Nat.testBit_shiftRight]
    congr 1; omega

private lemma relCodeOf_lt_K_rc {ϱ sMax j₁ j₂ p₂ τ_lo : ℕ}
    (hdiff₁ : j₁ ≤ j₂ + sMax) (hdiff₂ : j₂ ≤ j₁ + sMax) :
    relCodeOf ϱ sMax j₁ j₂ p₂ τ_lo < K_rc sMax := by
  unfold relCodeOf K_rc
  have hpow0 : 1 ≤ 2 ^ (sMax + 1) := Nat.one_le_two_pow
  split_ifs with h
  · omega
  · dsimp only
    have hd : 1 ≤ j₂ - j₁ := by omega
    have hds : j₂ - j₁ ≤ sMax := by omega
    have hmod : (p₂ ^^^ (τ_lo >>> (ϱ - j₂))) % 2 ^ (j₂ - j₁) < 2 ^ (j₂ - j₁) :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    have hpow : 2 ^ (j₂ - j₁) + 2 ^ (j₂ - j₁) ≤ 2 ^ (sMax + 1) := by
      have : 2 ^ (j₂ - j₁ + 1) ≤ 2 ^ (sMax + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ'] at this; omega
    have hge2 : 2 ≤ 2 ^ (j₂ - j₁) := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hd; simpa using this
    omega

private lemma applyRelCode_relCodeOf {ϱ sMax j₁ j₂ a₁ τ_lo : ℕ}
    (hj₁ : j₁ ≤ ϱ) (hj₂ : j₂ ≤ ϱ) (hdiff₁ : j₁ ≤ j₂ + sMax) (hdiff₂ : j₂ ≤ j₁ + sMax) :
    let p₁ := a₁ >>> (ϱ - j₁)
    let p₂ := (a₁ ^^^ τ_lo) >>> (ϱ - j₂)
    applyRelCode ϱ sMax j₁ p₁ τ_lo (relCodeOf ϱ sMax j₁ j₂ p₂ τ_lo) = some (j₂, p₂) := by
  intro p₁ p₂
  unfold applyRelCode relCodeOf
  by_cases h : j₂ ≤ j₁
  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]
    congr 1; refine Prod.ext (by omega) ?_
    dsimp only [p₁, p₂]
    rw [← shiftRight_xor_eq, shiftRight_add_eq]
    congr 1; omega
  · rw [if_neg h]
    set d := j₂ - j₁
    set q := (p₂ ^^^ (τ_lo >>> (ϱ - j₂))) % 2 ^ d
    have hd1 : 1 ≤ d := by omega
    have hds : d ≤ sMax := by omega
    have h2d : 2 ≤ 2 ^ d := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hd1; simpa using this
    have hnotle : ¬((sMax + 1) + (2 ^ d + q - 2) ≤ sMax) := by omega
    rw [if_neg hnotle]
    have hm : (sMax + 1) + (2 ^ d + q - 2) - (sMax + 1) + 2 = 2 ^ d + q := by omega
    have hqlt : q < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
    have hlog : Nat.log 2 (2 ^ d + q) = d :=
      Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩) |>.mpr ⟨by omega, by rw [pow_succ']; omega⟩
    dsimp only
    rw [hm, hlog]
    have hqeq : 2 ^ d + q - 2 ^ d = q := by omega
    rw [hqeq, if_pos ⟨hd1, hds, by omega⟩]
    congr 1; refine Prod.ext (by omega) ?_
    have hj2eq : j₁ + d = j₂ := by omega
    rw [hj2eq]
    have ha1_eq : a₁ >>> (ϱ - j₂) = p₂ ^^^ (τ_lo >>> (ϱ - j₂)) := by
      dsimp only [p₂]; rw [shiftRight_xor_eq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hp1_eq : p₁ = (a₁ >>> (ϱ - j₂)) >>> d := by
      dsimp only [p₁]; rw [shiftRight_add_eq]; congr 1; omega
    have hq_eq' : q = (a₁ >>> (ϱ - j₂)) % 2 ^ d := by dsimp only [q]; rw [← ha1_eq]
    dsimp only
    rw [hp1_eq, hq_eq', shiftLeft_xor_mod_eq, ← shiftRight_xor_eq]

private lemma card_applyRelCode_preimage_le (ϱ sMax j₂ p₂ τ_lo : ℕ) :
    (Finset.univ.filter fun t : Fin (2 * 2 ^ ϱ) × Fin (K_rc sMax) =>
      t.1.1 < 2 * 2 ^ ϱ - 1 ∧
      applyRelCode ϱ sMax (depthOfSlot t.1.1) (prefixOfSlot t.1.1) τ_lo t.2.1 = some (j₂, p₂)).card ≤
    K_rc sMax := by
  let S := Finset.univ.filter fun t : Fin (2 * 2 ^ ϱ) × Fin (K_rc sMax) =>
    t.1.1 < 2 * 2 ^ ϱ - 1 ∧
    applyRelCode ϱ sMax (depthOfSlot t.1.1) (prefixOfSlot t.1.1) τ_lo t.2.1 = some (j₂, p₂)
  have hS_inj : ∀ t ∈ S, depthOfSlot t.1.1 ≤ ϱ ∧ prefixOfSlot t.1.1 < 2 ^ depthOfSlot t.1.1 := by
    intro ⟨sl, rc⟩ hmem
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have h1 : sl.1 + 1 < 2 ^ (ϱ + 1) := by rw [pow_succ']; omega
    have hpos : 0 < sl.1 + 1 := Nat.succ_pos _
    have hlog_le : Nat.log 2 (sl.1 + 1) ≤ ϱ := by
      by_contra hgt
      have hge : ϱ + 1 ≤ Nat.log 2 (sl.1 + 1) := by omega
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge
      have h2 := Nat.pow_log_le_self 2 (by omega : sl.1 + 1 ≠ 0)
      omega
    have hlt2 : sl.1 + 1 < 2 ^ (Nat.log 2 (sl.1 + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) _
    have hle2 : 2 ^ Nat.log 2 (sl.1 + 1) ≤ sl.1 + 1 := Nat.pow_log_le_self 2 (by omega)
    rw [pow_succ'] at hlt2
    exact ⟨hlog_le, by dsimp only; unfold prefixOfSlot depthOfSlot; omega⟩
  let encode (t : Fin (2 * 2 ^ ϱ) × Fin (K_rc sMax)) : ℕ :=
    if t.2.1 ≤ sMax then
      let d := t.2.1
      let q := (prefixOfSlot t.1.1 ^^^ (τ_lo >>> (ϱ - (j₂ + d)))) % 2 ^ d
      (sMax + 1) + (2 ^ d - 1) + q
    else
      Nat.log 2 (t.2.1 - (sMax + 1) + 2)
  have hlt_K : ∀ t ∈ S, encode t < K_rc sMax := by
    intro ⟨sl, rc⟩ hmem
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    unfold encode K_rc
    have hpow0 : 1 ≤ 2 ^ (sMax + 1) := Nat.one_le_two_pow
    by_cases hrc : rc.1 ≤ sMax
    · rw [if_pos hrc]; dsimp only
      have hq : (prefixOfSlot sl.1 ^^^ (τ_lo >>> (ϱ - (j₂ + rc.1)))) % 2 ^ rc.1 < 2 ^ rc.1 :=
        Nat.mod_lt _ (Nat.two_pow_pos _)
      have hpow : 2 ^ rc.1 + 2 ^ rc.1 ≤ 2 ^ (sMax + 1) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show rc.1 + 1 ≤ sMax + 1 by omega)
        rw [pow_succ'] at this; omega
      have h1 : 1 ≤ 2 ^ rc.1 := Nat.one_le_two_pow
      omega
    · rw [if_neg hrc]; dsimp only
      unfold applyRelCode at hmem
      rw [if_neg hrc] at hmem
      dsimp only at hmem
      split_ifs at hmem with hcond
      · omega
      · cases hmem.2
  have hinj : Set.InjOn encode (S : Set _) := by
    intro ⟨sl₁, rc₁⟩ h₁ ⟨sl₂, rc₂⟩ h₂ hEq
    have h₁' := Finset.mem_coe.mp h₁; have h₂' := Finset.mem_coe.mp h₂
    have hb₁ := hS_inj ⟨sl₁, rc₁⟩ h₁'; have hb₂ := hS_inj ⟨sl₂, rc₂⟩ h₂'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁' h₂'
    have hslot_eq : ∀ sl, sl < 2 * 2 ^ ϱ - 1 → colSlot (depthOfSlot sl) (prefixOfSlot sl) = sl := by
      intro sl hsl
      unfold colSlot depthOfSlot prefixOfSlot
      have := Nat.pow_log_le_self 2 (by omega : sl + 1 ≠ 0)
      have := Nat.one_le_two_pow (n := Nat.log 2 (sl + 1))
      omega
    have hside : (rc₁.1 ≤ sMax) ↔ (rc₂.1 ≤ sMax) := by
      constructor <;> intro hs
      · by_contra hns
        dsimp only [encode] at hEq
        rw [if_pos hs, if_neg hns] at hEq
        unfold applyRelCode at h₂'; rw [if_neg hns] at h₂'; dsimp only at h₂'
        split_ifs at h₂' with hc2
        · omega
        · cases h₂'.2
      · by_contra hns
        dsimp only [encode] at hEq
        rw [if_neg hns, if_pos hs] at hEq
        unfold applyRelCode at h₁'; rw [if_neg hns] at h₁'; dsimp only at h₁'
        split_ifs at h₁' with hc1
        · omega
        · cases h₁'.2
    by_cases hs : rc₁.1 ≤ sMax
    · have hs₂ : rc₂.1 ≤ sMax := hside.mp hs
      dsimp only [encode] at hEq; rw [if_pos hs, if_pos hs₂] at hEq
      have hq₁ : (prefixOfSlot sl₁.1 ^^^ (τ_lo >>> (ϱ - (j₂ + rc₁.1)))) % 2 ^ rc₁.1 < 2 ^ rc₁.1 :=
        Nat.mod_lt _ (Nat.two_pow_pos _)
      have hq₂ : (prefixOfSlot sl₂.1 ^^^ (τ_lo >>> (ϱ - (j₂ + rc₂.1)))) % 2 ^ rc₂.1 < 2 ^ rc₂.1 :=
        Nat.mod_lt _ (Nat.two_pow_pos _)
      have hrc_eq : rc₁.1 = rc₂.1 := by
        by_contra hne
        have h1 : 2 ^ rc₁.1 - 1 + (prefixOfSlot sl₁.1 ^^^ (τ_lo >>> (ϱ - (j₂ + rc₁.1)))) % 2 ^ rc₁.1 =
            2 ^ rc₂.1 - 1 + (prefixOfSlot sl₂.1 ^^^ (τ_lo >>> (ϱ - (j₂ + rc₂.1)))) % 2 ^ rc₂.1 := by omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hp : 2 ^ (rc₁.1 + 1) ≤ 2 ^ rc₂.1 := Nat.pow_le_pow_right (by omega) hlt
          rw [pow_succ'] at hp; have := Nat.one_le_two_pow (n := rc₁.1); have := Nat.one_le_two_pow (n := rc₂.1); omega
        · have hp : 2 ^ (rc₂.1 + 1) ≤ 2 ^ rc₁.1 := Nat.pow_le_pow_right (by omega) hgt
          rw [pow_succ'] at hp; have := Nat.one_le_two_pow (n := rc₁.1); have := Nat.one_le_two_pow (n := rc₂.1); omega
      have hrc : rc₁ = rc₂ := Fin.ext hrc_eq; subst hrc
      have hq_eq : (prefixOfSlot sl₁.1 ^^^ (τ_lo >>> (ϱ - (j₂ + rc₁.1)))) % 2 ^ rc₁.1 =
          (prefixOfSlot sl₂.1 ^^^ (τ_lo >>> (ϱ - (j₂ + rc₁.1)))) % 2 ^ rc₁.1 := by omega
      unfold applyRelCode at h₁' h₂'
      rw [if_pos hs] at h₁' h₂'
      split_ifs at h₁' with hj1
      swap; · cases h₁'.2
      split_ifs at h₂' with hj2
      swap; · cases h₂'.2
      have hp1 := Prod.mk.inj (Option.some.inj h₁'.2)
      have hp2 := Prod.mk.inj (Option.some.inj h₂'.2)
      have hd1 : depthOfSlot sl₁.1 = j₂ + rc₁.1 := by omega
      have hd2 : depthOfSlot sl₂.1 = j₂ + rc₁.1 := by omega
      rw [hd1] at hp1; rw [hd2] at hp2
      have hdiv_eq : (prefixOfSlot sl₁.1 ^^^ (τ_lo >>> (ϱ - (j₂ + rc₁.1)))) >>> rc₁.1 =
          (prefixOfSlot sl₂.1 ^^^ (τ_lo >>> (ϱ - (j₂ + rc₁.1)))) >>> rc₁.1 := hp1.2.trans hp2.2.symm
      have hxor_eq : prefixOfSlot sl₁.1 ^^^ (τ_lo >>> (ϱ - (j₂ + rc₁.1))) =
          prefixOfSlot sl₂.1 ^^^ (τ_lo >>> (ϱ - (j₂ + rc₁.1))) := by
        rw [← shiftLeft_xor_mod_eq (prefixOfSlot sl₁.1 ^^^ (τ_lo >>> (ϱ - (j₂ + rc₁.1)))) rc₁.1,
            ← shiftLeft_xor_mod_eq (prefixOfSlot sl₂.1 ^^^ (τ_lo >>> (ϱ - (j₂ + rc₁.1)))) rc₁.1,
            hdiv_eq, hq_eq]
      have hpre_eq : prefixOfSlot sl₁.1 = prefixOfSlot sl₂.1 := by
        have := congrArg (· ^^^ (τ_lo >>> (ϱ - (j₂ + rc₁.1)))) hxor_eq
        simpa [Nat.xor_assoc] using this
      have hsl_eq : sl₁.1 = sl₂.1 := by
        rw [← hslot_eq sl₁.1 h₁'.1, ← hslot_eq sl₂.1 h₂'.1, hd1, hd2, hpre_eq]
      exact Prod.ext (Fin.ext hsl_eq) rfl
    · have hs₂ : ¬rc₂.1 ≤ sMax := fun h => hs (hside.mpr h)
      unfold encode at hEq; rw [if_neg hs, if_neg hs₂] at hEq
      unfold applyRelCode at h₁' h₂'
      rw [if_neg hs] at h₁'; rw [if_neg hs₂] at h₂'
      dsimp only at h₁' h₂'
      split_ifs at h₁' with hc1
      swap; · cases h₁'.2
      split_ifs at h₂' with hc2
      swap; · cases h₂'.2
      have hp1 := Prod.mk.inj (Option.some.inj h₁'.2)
      have hp2 := Prod.mk.inj (Option.some.inj h₂'.2)
      set d₁ := Nat.log 2 (rc₁.1 - (sMax + 1) + 2)
      set d₂ := Nat.log 2 (rc₂.1 - (sMax + 1) + 2)
      have hd_eq : d₁ = d₂ := hEq
      have hj_eq : depthOfSlot sl₁.1 = depthOfSlot sl₂.1 := by omega
      have hxor_eq : ((prefixOfSlot sl₁.1 <<< d₁) ^^^ (rc₁.1 - (sMax + 1) + 2 - 2 ^ d₁)) =
          ((prefixOfSlot sl₂.1 <<< d₁) ^^^ (rc₂.1 - (sMax + 1) + 2 - 2 ^ d₁)) := by
        have h1' : (((prefixOfSlot sl₁.1 <<< d₁) ^^^ (rc₁.1 - (sMax + 1) + 2 - 2 ^ d₁)) ^^^
            (τ_lo >>> (ϱ - j₂))) = p₂ := by
          have := hp1.2; rw [hp1.1] at this; exact this
        have h2' : (((prefixOfSlot sl₂.1 <<< d₁) ^^^ (rc₂.1 - (sMax + 1) + 2 - 2 ^ d₁)) ^^^
            (τ_lo >>> (ϱ - j₂))) = p₂ := by
          have := hp2.2; rw [hp2.1] at this; rw [hd_eq]; exact this
        have := congrArg (· ^^^ (τ_lo >>> (ϱ - j₂))) (h1'.trans h2'.symm)
        simpa [Nat.xor_assoc] using this
      have hq1_lt : rc₁.1 - (sMax + 1) + 2 - 2 ^ d₁ < 2 ^ d₁ := by
        have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (rc₁.1 - (sMax + 1) + 2)
        have hle := Nat.pow_log_le_self 2 (by omega : rc₁.1 - (sMax + 1) + 2 ≠ 0)
        change rc₁.1 - (sMax + 1) + 2 < 2 ^ (d₁ + 1) at hlt
        change 2 ^ d₁ ≤ rc₁.1 - (sMax + 1) + 2 at hle
        rw [pow_succ'] at hlt; omega
      have hq2_lt : rc₂.1 - (sMax + 1) + 2 - 2 ^ d₁ < 2 ^ d₁ := by
        rw [hd_eq]
        have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (rc₂.1 - (sMax + 1) + 2)
        have hle := Nat.pow_log_le_self 2 (by omega : rc₂.1 - (sMax + 1) + 2 ≠ 0)
        change rc₂.1 - (sMax + 1) + 2 < 2 ^ (d₂ + 1) at hlt
        change 2 ^ d₂ ≤ rc₂.1 - (sMax + 1) + 2 at hle
        rw [pow_succ'] at hlt; omega
      have hpre_eq : prefixOfSlot sl₁.1 = prefixOfSlot sl₂.1 := by
        apply Nat.eq_of_testBit_eq; intro k
        have htb := congrArg (fun n => Nat.testBit n (k + d₁)) hxor_eq
        simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, show d₁ ≤ k + d₁ by omega, decide_true,
          Bool.true_and, Nat.add_sub_cancel, Nat.testBit_lt_two_pow (lt_of_lt_of_le hq1_lt
            (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d₁ k))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hq2_lt
            (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d₁ k))), Bool.xor_false] at htb
        exact htb
      have hq_eq : rc₁.1 - (sMax + 1) + 2 - 2 ^ d₁ = rc₂.1 - (sMax + 1) + 2 - 2 ^ d₁ := by
        rw [hpre_eq] at hxor_eq
        have := congrArg ((prefixOfSlot sl₂.1 <<< d₁) ^^^ ·) hxor_eq
        simpa [← Nat.xor_assoc] using this
      have hrc_eq : rc₁.1 = rc₂.1 := by
        have hle1 : 2 ^ d₁ ≤ rc₁.1 - (sMax + 1) + 2 := Nat.pow_log_le_self 2 (by omega)
        have hle2 : 2 ^ d₂ ≤ rc₂.1 - (sMax + 1) + 2 := Nat.pow_log_le_self 2 (by omega)
        have hle2' : 2 ^ d₁ ≤ rc₂.1 - (sMax + 1) + 2 := hd_eq ▸ hle2
        omega
      have hsl_eq : sl₁.1 = sl₂.1 := by
        rw [← hslot_eq sl₁.1 h₁'.1, ← hslot_eq sl₂.1 h₂'.1, hj_eq, hpre_eq]
      exact Prod.ext (Fin.ext hsl_eq) (Fin.ext hrc_eq)
  have hle := Finset.card_le_card_of_injOn encode
    (fun t ht => Finset.mem_coe.mpr (Finset.mem_range.mpr (hlt_K t (Finset.mem_coe.mp ht)))) hinj
  simpa only [Finset.card_range] using hle

/-! ## Section 2: Parallel-Prefix Thin-Pack Binning & `remCap` Greedy Pairing -/

private lemma packIdx_lt_A {r A SB : ℕ} (_hSB : 0 < SB)
    (αOrd : Fin r → ℕ) (_hα_inj : Function.Injective αOrd)
    (inColThin : Fin r → Bool) (w : Fin r → ℕ)
    (hsum : ∑ i ∈ Finset.univ.filter (fun i => inColThin i = true), w i ≤ A * SB)
    (i : Fin r) (hi : inColThin i = true) (hwi : 0 < w i) :
    (∑ i' ∈ Finset.univ.filter (fun i' => inColThin i' = true ∧ αOrd i' < αOrd i), w i') / SB < A := by
  have hsub : (Finset.univ.filter (fun i' => inColThin i' = true ∧ αOrd i' < αOrd i)) ∪ {i} ⊆
      Finset.univ.filter (fun i' => inColThin i' = true) := by
    intro j hj
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with ⟨h1, _⟩ | rfl
    · exact h1
    · exact hi
  have hdisj : Disjoint (Finset.univ.filter (fun i' => inColThin i' = true ∧ αOrd i' < αOrd i)) {i} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _; exact not_lt.mpr le_rfl
  have hle : (∑ i' ∈ Finset.univ.filter (fun i' => inColThin i' = true ∧ αOrd i' < αOrd i), w i') + w i ≤
      A * SB := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_union hdisj, Finset.sum_singleton] at h1
    exact le_trans h1 hsum
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)

private lemma packDem_lt_two_mul {r SB : ℕ} (hSB : 0 < SB)
    (αOrd : Fin r → ℕ) (hα_inj : Function.Injective αOrd)
    (inColThin : Fin r → Bool) (w : Fin r → ℕ) (hw : ∀ i, w i ≤ SB) (m : ℕ) :
    let pref (i : Fin r) : ℕ :=
      ∑ i' ∈ Finset.univ.filter (fun i' => inColThin i' = true ∧ αOrd i' < αOrd i), w i'
    (∑ i ∈ Finset.univ.filter (fun i => inColThin i = true ∧ pref i / SB = m), w i) < 2 * SB := by
  intro pref
  let Pm := Finset.univ.filter (fun i : Fin r => inColThin i = true ∧ pref i / SB = m)
  change ∑ i ∈ Pm, w i < 2 * SB
  rcases Pm.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.sum_empty]; omega
  · obtain ⟨iMax, hiMax_mem, hiMax⟩ := Finset.exists_max_image Pm αOrd hne
    obtain ⟨iMin, hiMin_mem, hiMin⟩ := Finset.exists_min_image Pm αOrd hne
    have hMax_lt : pref iMax < (m + 1) * SB := by
      have hm := (Finset.mem_filter.mp hiMax_mem).2.2
      have h1 := Nat.div_add_mod (pref iMax) SB
      have h2 := Nat.mod_lt (pref iMax) hSB
      nlinarith
    have hMin_ge : m * SB ≤ pref iMin := by
      have hm := (Finset.mem_filter.mp hiMin_mem).2.2
      have h1 := Nat.div_add_mod (pref iMin) SB
      rw [hm, Nat.mul_comm] at h1; omega
    have hsub : (Pm.erase iMax) ∪ (Finset.univ.filter (fun i' => inColThin i' = true ∧ αOrd i' < αOrd iMin)) ⊆
        Finset.univ.filter (fun i' => inColThin i' = true ∧ αOrd i' < αOrd iMax) := by
      intro j hj
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Pm] at hj ⊢
      rcases hj with ⟨hneMax, hct, hm⟩ | ⟨hct, hltMin⟩
      · have hle := hiMax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hct, hm⟩)
        have hlt : αOrd j < αOrd iMax := lt_of_le_of_ne hle (fun heq => hneMax (hα_inj heq))
        exact ⟨hct, hlt⟩
      · have hle := hiMax iMin hiMin_mem
        exact ⟨hct, lt_of_lt_of_le hltMin hle⟩
    have hdisj : Disjoint (Pm.erase iMax)
        (Finset.univ.filter (fun i' => inColThin i' = true ∧ αOrd i' < αOrd iMin)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Pm] at hj1 hj2
      have hle := hiMin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1.2⟩)
      omega
    have hsum_er : (∑ j ∈ Pm.erase iMax, w j) + pref iMin ≤ pref iMax := by
      have h := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_union hdisj] at h
      exact h
    have hsplit : ∑ i ∈ Pm, w i = (∑ i ∈ Pm.erase iMax, w i) + w iMax :=
      (Finset.sum_erase_add Pm w hiMax_mem).symm
    have hwMax := hw iMax
    have hmul : (m + 1) * SB = m * SB + SB := Nat.add_one_mul m SB
    omega

private def greedyLoop {A K₁ : ℕ} (Su : ℕ) (initTT : Fin K₁ → ℕ)
    (packH packD : Fin A → ℕ) :
    (Fin K₁ → ℕ) × (Fin K₁ → ℕ) × (Fin A → Option (Fin K₁ × ℕ)) × Bool :=
  Fin.foldl A
    (fun (st : (Fin K₁ → ℕ) × (Fin K₁ → ℕ) × (Fin A → Option (Fin K₁ × ℕ)) × Bool)
        (m : Fin A) =>
      let remCap := st.1
      let usedH := st.2.1
      let asgn := st.2.2.1
      let stopped := st.2.2.2
      let km := packH m
      let dm := packD m
      if stopped || decide (km = 0) then st
      else
        match (List.finRange K₁).find? (fun rIdx => decide (dm ≤ remCap rIdx)) with
        | none => (remCap, usedH, asgn, true)
        | some rIdx =>
            (fun r' => if r' = rIdx then remCap r' - dm else remCap r',
             fun r' => if r' = rIdx then usedH r' + km else usedH r',
             fun m' => if m' = m then some (rIdx, usedH rIdx) else asgn m',
             false))
    (fun rIdx => Su * initTT rIdx, fun _ => 0, fun _ => none, false)

private lemma fin_foldl_induction {α : Type*} {n : ℕ} (f : α → Fin n → α) (init : α)
    (P : ℕ → α → Prop) (h0 : P 0 init)
    (hstep : ∀ (st : α) (i : Fin n), P i.1 st → P (i.1 + 1) (f st i)) :
    P n (Fin.foldl n f init) := by
  induction n generalizing init with
  | zero => simpa [Fin.foldl, Fin.foldl.loop] using h0
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    have hprev : P n (Fin.foldl n (fun st i => f st i.castSucc) init) :=
      ih (fun st i => f st i.castSucc) init h0 (fun st i hi => hstep st i.castSucc hi)
    exact hstep _ (Fin.last n) hprev

private lemma greedyLoop_spec {A K₁ Su SB : ℕ} (hSu : 0 < Su)
    (initTT : Fin K₁ → ℕ) (packH packD : Fin A → ℕ)
    (hHD : ∀ m, Su * packH m ≤ packD m)
    (hD_lt : ∀ m, packD m < 2 * SB) :
    let res := greedyLoop Su initTT packH packD
    let remCap := res.1; let usedH := res.2.1; let asgn := res.2.2.1; let stopped := res.2.2.2
    -- (1) Capacity & half-count invariant for every slot `rIdx`
    (∀ rIdx, remCap rIdx + (∑ m ∈ Finset.univ.filter (fun m => ∃ off, asgn m = some (rIdx, off)),
        packD m) = Su * initTT rIdx) ∧
    (∀ rIdx, usedH rIdx = ∑ m ∈ Finset.univ.filter (fun m => ∃ off, asgn m = some (rIdx, off)),
        packH m) ∧
    (∀ rIdx, remCap rIdx + Su * usedH rIdx ≤ Su * initTT rIdx) ∧
    (∀ rIdx, usedH rIdx ≤ initTT rIdx) ∧
    -- (2) Non-overlapping contiguous half-slices `[off, off + packH m)` inside `[0, initTT rIdx)`
    (∀ m rIdx off, asgn m = some (rIdx, off) →
      off + packH m ≤ usedH rIdx ∧
      off = ∑ m' ∈ Finset.univ.filter (fun m' : Fin A => m'.1 < m.1 ∧
          ∃ off', asgn m' = some (rIdx, off')), packH m') ∧
    -- (3) Either all packs with `packH m > 0` are assigned, or every slot has `remCap < 2 * SB`
    ((stopped = false ∧ ∀ m, 0 < packH m → (asgn m).isSome = true) ∨
     (stopped = true ∧ ∀ rIdx, remCap rIdx < 2 * SB)) := by
  let stepF (st : (Fin K₁ → ℕ) × (Fin K₁ → ℕ) × (Fin A → Option (Fin K₁ × ℕ)) × Bool) (m : Fin A) :=
    let remCap := st.1; let usedH := st.2.1; let asgn := st.2.2.1; let stopped := st.2.2.2
    let km := packH m; let dm := packD m
    if stopped || decide (km = 0) then st
    else
      match (List.finRange K₁).find? (fun rIdx => decide (dm ≤ remCap rIdx)) with
      | none => (remCap, usedH, asgn, true)
      | some rIdx =>
          (fun r' => if r' = rIdx then remCap r' - dm else remCap r',
           fun r' => if r' = rIdx then usedH r' + km else usedH r',
           fun m' => if m' = m then some (rIdx, usedH rIdx) else asgn m',
           false)
  let Inv (k : ℕ) (st : (Fin K₁ → ℕ) × (Fin K₁ → ℕ) × (Fin A → Option (Fin K₁ × ℕ)) × Bool) : Prop :=
    let remCap := st.1; let usedH := st.2.1; let asgn := st.2.2.1; let stopped := st.2.2.2
    (∀ m : Fin A, k ≤ m.1 → asgn m = none) ∧
    (∀ rIdx, remCap rIdx + (∑ m ∈ Finset.univ.filter (fun m : Fin A =>
        ∃ off, asgn m = some (rIdx, off)), packD m) = Su * initTT rIdx) ∧
    (∀ rIdx, usedH rIdx = ∑ m ∈ Finset.univ.filter (fun m : Fin A =>
        ∃ off, asgn m = some (rIdx, off)), packH m) ∧
    (∀ rIdx, remCap rIdx + Su * usedH rIdx ≤ Su * initTT rIdx) ∧
    (∀ m rIdx off, asgn m = some (rIdx, off) →
      off + packH m ≤ usedH rIdx ∧
      off = ∑ m' ∈ Finset.univ.filter (fun m' : Fin A => m'.1 < m.1 ∧
          ∃ off', asgn m' = some (rIdx, off')), packH m') ∧
    ((stopped = false ∧ ∀ m : Fin A, m.1 < k → 0 < packH m → (asgn m).isSome = true) ∨
     (stopped = true ∧ ∀ rIdx, remCap rIdx < 2 * SB))
  have hmain : Inv A (greedyLoop Su initTT packH packD) := by
    unfold greedyLoop
    refine fin_foldl_induction _ _ Inv ?_ ?_
    · refine ⟨fun _ _ => rfl, ?_, ?_, ?_, (fun _ _ _ h => by cases h), Or.inl ⟨rfl, fun _ h _ => by omega⟩⟩
      · intro rIdx; simp
      · intro rIdx; simp
      · intro rIdx; simp
    · intro st m ih
      obtain ⟨hnone, hcap, hused, hinv, hoff, hstop⟩ := ih
      change Inv (m.1 + 1) (stepF st m)
      dsimp only [stepF]
      by_cases hskip : st.2.2.2 = true ∨ packH m = 0
      · have hcond : (st.2.2.2 || decide (packH m = 0)) = true := by
          rcases hskip with h1 | h2
          · simp [h1]
          · simp [h2]
        rw [if_pos hcond]
        refine ⟨fun m' hm' => hnone m' (by omega), hcap, hused, hinv, hoff, ?_⟩
        rcases hstop with ⟨hsf, hall⟩ | ⟨hst, hrem⟩
        · rcases hskip with hst | hk0
          · rw [hsf] at hst; cases hst
          · left; refine ⟨hsf, fun m' hm' hpos => ?_⟩
            by_cases heq : m'.1 = m.1
            · have : m' = m := Fin.ext heq; subst this; omega
            · exact hall m' (by omega) hpos
        · exact Or.inr ⟨hst, hrem⟩
      · push Not at hskip
        have hsf : st.2.2.2 = false := Bool.eq_false_iff.mpr hskip.1
        have hcond : (st.2.2.2 || decide (packH m = 0)) = false := by simp [hsf, hskip.2]
        rw [if_neg (by rw [hcond]; decide)]
        cases hfind : (List.finRange K₁).find? (fun rIdx => decide (packD m ≤ st.1 rIdx)) with
        | none =>
          have hall_lt : ∀ rIdx : Fin K₁, st.1 rIdx < 2 * SB := fun rIdx => by
            have hfalse := List.find?_eq_none.mp hfind rIdx (List.mem_finRange rIdx)
            have hnotle : ¬(packD m ≤ st.1 rIdx) := by simpa using hfalse
            have hlt := hD_lt m
            omega
          exact ⟨fun m' hm' => hnone m' (by omega), hcap, hused, hinv, hoff, Or.inr ⟨rfl, hall_lt⟩⟩
        | some rIdx =>
          dsimp only [Inv]
          have hdm_le : packD m ≤ st.1 rIdx := by
            simpa using List.find?_some hfind
          have hm_none : st.2.2.1 m = none := hnone m le_rfl
          have hfilt_eq : ∀ r' : Fin K₁,
              (Finset.univ.filter fun m' : Fin A =>
                ∃ off, (if m' = m then some (rIdx, st.2.1 rIdx) else st.2.2.1 m') = some (r', off)) =
              if r' = rIdx then
                insert m (Finset.univ.filter fun m' : Fin A => ∃ off, st.2.2.1 m' = some (r', off))
              else Finset.univ.filter fun m' : Fin A => ∃ off, st.2.2.1 m' = some (r', off) := by
            intro r'; ext m'
            split_ifs with hr
            · subst hr; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hmm : m' = m
              · subst hmm; simp [hm_none]
              · simp [hmm]
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hmm : m' = m
              · subst hmm; simp [hm_none, Ne.symm hr]
              · simp [hmm]
          have hm_notMem : m ∉ Finset.univ.filter (fun m' : Fin A => ∃ off, st.2.2.1 m' = some (rIdx, off)) := by
            simp [hm_none]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro m' hm'
            rw [if_neg (by intro heq; subst heq; omega)]
            exact hnone m' (by omega)
          · intro r'
            rw [hfilt_eq r']
            by_cases hr : r' = rIdx
            · subst hr; rw [if_pos rfl, if_pos rfl, Finset.sum_insert hm_notMem]
              have hc := hcap r'; omega
            · rw [if_neg hr, if_neg hr]; exact hcap r'
          · intro r'
            rw [hfilt_eq r']
            by_cases hr : r' = rIdx
            · subst hr; rw [if_pos rfl, if_pos rfl, Finset.sum_insert hm_notMem]
              have hu := hused r'; omega
            · rw [if_neg hr, if_neg hr]; exact hused r'
          · intro r'
            by_cases hr : r' = rIdx
            · subst hr; rw [if_pos rfl, if_pos rfl]
              have hi := hinv r'; have hhd := hHD m
              have hmul : Su * (st.2.1 r' + packH m) = Su * st.2.1 r' + Su * packH m := Nat.mul_add _ _ _
              omega
            · rw [if_neg hr, if_neg hr]; exact hinv r'
          · intro m' r' off hEq
            by_cases hmm : m' = m
            · subst hmm; rw [if_pos rfl] at hEq
              rcases Prod.mk.inj (Option.some.inj hEq) with ⟨hr_eq, ho_eq⟩
              subst hr_eq; subst ho_eq
              refine ⟨by rw [if_pos rfl], ?_⟩
              rw [hused rIdx]
              congr 1; ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro ⟨o, ho⟩
                have hlt : j.1 < m'.1 := by
                  by_contra hge; rw [hnone j (by omega)] at ho; cases ho
                refine ⟨hlt, o, ?_⟩
                rw [if_neg (by intro h; subst h; omega)]; exact ho
              · rintro ⟨hlt, o, ho⟩
                rw [if_neg (by intro h; subst h; omega)] at ho
                exact ⟨o, ho⟩
            · rw [if_neg hmm] at hEq
              have hlt : m'.1 < m.1 := by
                by_contra hge; rw [hnone m' (by omega)] at hEq; cases hEq
              obtain ⟨hle_u, hoff_eq⟩ := hoff m' r' off hEq
              refine ⟨?_, ?_⟩
              · split_ifs <;> omega
              · rw [hoff_eq]; congr 1; ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hj, o, ho⟩; refine ⟨hj, o, ?_⟩
                  rw [if_neg (by intro h; subst h; omega)]; exact ho
                · rintro ⟨hj, o, ho⟩; refine ⟨hj, o, ?_⟩
                  rw [if_neg (by intro h; subst h; omega)] at ho; exact ho
          · left; refine ⟨rfl, fun m' hm' hpos => ?_⟩
            by_cases hmm : m' = m
            · subst hmm; simp
            · rw [if_neg hmm]
              rcases hstop with ⟨_, hall⟩ | ⟨hst, _⟩
              · exact hall m' (by omega) hpos
              · rw [hsf] at hst; cases hst
  obtain ⟨_, hcap, hused, hinv, hoff, hstop⟩ := hmain
  refine ⟨hcap, hused, hinv, fun rIdx => ?_, hoff,
    hstop.imp (fun ⟨hsf, hall⟩ => ⟨hsf, fun m => hall m m.2⟩) id⟩
  have h1 := hinv rIdx
  have h2 : Su * (greedyLoop Su initTT packH packD).2.1 rIdx ≤ Su * initTT rIdx := by omega
  exact Nat.le_of_mul_le_mul_left h2 hSu

/-! ## Section 3: Expectation Bound via `halving_mixing` -/

private lemma col_pairing_lower_bound {A K₁ S_scale B u : ℕ}
    (hS : 0 < S_scale) (hu : 0 < u)
    (initTT : Fin K₁ → ℕ) (packH packD : Fin A → ℕ)
    (hHD : ∀ m, S_scale * u * packH m ≤ packD m)
    (hD_lt : ∀ m, packD m < 2 * (S_scale * B))
    (TT_int TK TN tethThin extraThin : ℕ)
    (hTT_le_TK : TT_int + (∑ rIdx : Fin K₁, initTT rIdx) * u ≤ TK)
    (hTN_eq : (∑ m : Fin A, packH m) * u = TN)
    (hDem_eq : ∑ m : Fin A, packD m = S_scale * TN + S_scale * tethThin + extraThin) :
    let res := greedyLoop (S_scale * u) initTT packH packD
    let asgn := res.2.2.1
    let pairedU : ℕ := (∑ m : Fin A, if (asgn m).isSome then packH m else 0) * u
    (1 / 2 : ℝ) * (((TT_int + (∑ rIdx : Fin K₁, initTT rIdx) * u : ℕ) : ℝ) -
        |(TK : ℝ) - (TN : ℝ)|) -
      (2 * K₁ * B : ℝ) - (tethThin : ℝ) - (extraThin : ℝ) / (S_scale : ℝ) ≤
      (TT_int : ℝ) / 2 + (pairedU : ℝ) := by
  intro res asgn pairedU
  have hSu : 0 < S_scale * u := Nat.mul_pos hS hu
  obtain ⟨hcap, _, _, _, _, hstop⟩ := greedyLoop_spec hSu initTT packH packD hHD hD_lt
  set TT_cross := (∑ rIdx : Fin K₁, initTT rIdx) * u
  have hS_pos : (0 : ℝ) < S_scale := Nat.cast_pos.mpr hS
  have h_case : (TN : ℝ) ≤ (pairedU : ℝ) ∨
      (TT_cross : ℝ) - (2 * K₁ * B : ℝ) - (tethThin : ℝ) - (extraThin : ℝ) / (S_scale : ℝ) ≤
        (pairedU : ℝ) := by
    rcases hstop with ⟨_, hall⟩ | ⟨_, hrem⟩
    · left
      have heq : pairedU = TN := by
        dsimp only [pairedU]; rw [← hTN_eq]; congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hk : packH m = 0
        · simp [hk]
        · rw [if_pos (hall m (by omega))]
      rw [heq]
    · right
      have hpart : (∑ rIdx : Fin K₁, ∑ m ∈ Finset.univ.filter (fun m => ∃ off, asgn m = some (rIdx, off)),
          packD m) = ∑ m ∈ Finset.univ.filter (fun m => (asgn m).isSome = true), packD m := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext m; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          cases hm : asgn m with
          | none => simp
          | some pr => exact ⟨fun _ => rfl, fun _ => ⟨pr.1, pr.2, rfl⟩⟩
        · intro r₁ _ r₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rcases h1 with ⟨o1, h1⟩; rcases h2 with ⟨o2, h2⟩
          rw [h1] at h2; exact hne (Prod.mk.inj (Option.some.inj h2)).1
      have hsum_cap : (∑ rIdx : Fin K₁, res.1 rIdx) +
          (∑ m ∈ Finset.univ.filter (fun m => (asgn m).isSome = true), packD m) =
          S_scale * TT_cross := by
        rw [← hpart, ← Finset.sum_add_distrib]
        calc ∑ rIdx : Fin K₁, (res.1 rIdx + ∑ m ∈ Finset.univ.filter (fun m => ∃ off, asgn m = some (rIdx, off)),
                packD m)
            = ∑ rIdx : Fin K₁, S_scale * u * initTT rIdx :=
              Finset.sum_congr rfl fun rIdx _ => hcap rIdx
          _ = S_scale * ((∑ rIdx : Fin K₁, initTT rIdx) * u) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun rIdx _ => by ring
      have hrem_sum : ∑ rIdx : Fin K₁, res.1 rIdx ≤ K₁ * (2 * (S_scale * B)) := by
        calc ∑ rIdx : Fin K₁, res.1 rIdx
            ≤ ∑ _rIdx : Fin K₁, 2 * (S_scale * B) := Finset.sum_le_sum fun r _ => le_of_lt (hrem r)
          _ = K₁ * (2 * (S_scale * B)) := by simp
      have hdiff_asgn : (∑ m ∈ Finset.univ.filter (fun m => (asgn m).isSome = true), packD m) ≤
          S_scale * pairedU + (S_scale * tethThin + extraThin) := by
        have hsplitD : (∑ m ∈ Finset.univ.filter (fun m => (asgn m).isSome = true), packD m) +
            (∑ m ∈ Finset.univ.filter (fun m => ¬((asgn m).isSome = true)), packD m) =
            ∑ m : Fin A, packD m := Finset.sum_filter_add_sum_filter_not _ _ _
        have hsplitH : (∑ m ∈ Finset.univ.filter (fun m => (asgn m).isSome = true), S_scale * u * packH m) +
            (∑ m ∈ Finset.univ.filter (fun m => ¬((asgn m).isSome = true)), S_scale * u * packH m) =
            S_scale * TN := by
          rw [Finset.sum_filter_add_sum_filter_not, ← Finset.mul_sum, ← hTN_eq]; ring
        have hunasgn : (∑ m ∈ Finset.univ.filter (fun m => ¬((asgn m).isSome = true)), S_scale * u * packH m) ≤
            (∑ m ∈ Finset.univ.filter (fun m => ¬((asgn m).isSome = true)), packD m) :=
          Finset.sum_le_sum fun m _ => hHD m
        have hpaired_eq : (∑ m ∈ Finset.univ.filter (fun m => (asgn m).isSome = true), S_scale * u * packH m) =
            S_scale * pairedU := by
          dsimp only [pairedU]; rw [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs <;> ring
        omega
      have hnat : S_scale * TT_cross ≤ K₁ * (2 * (S_scale * B)) + S_scale * pairedU + (S_scale * tethThin + extraThin) := by
        omega
      have hreal : ((S_scale : ℝ) * (TT_cross : ℝ)) ≤
          (K₁ : ℝ) * (2 * ((S_scale : ℝ) * (B : ℝ))) + (S_scale : ℝ) * (pairedU : ℝ) +
          ((S_scale : ℝ) * (tethThin : ℝ) + (extraThin : ℝ)) := by exact_mod_cast hnat
      have hdiv : (TT_cross : ℝ) ≤ (2 * K₁ * B : ℝ) + (pairedU : ℝ) + (tethThin : ℝ) + (extraThin : ℝ) / (S_scale : ℝ) := by
        have := div_le_div_of_nonneg_right hreal (le_of_lt hS_pos)
        field_simp at this ⊢; linarith
      linarith
  have hTT_le : (TT_int : ℝ) + (TT_cross : ℝ) ≤ (TK : ℝ) := by exact_mod_cast hTT_le_TK
  have habs : (TK : ℝ) - (TN : ℝ) ≤ |(TK : ℝ) - (TN : ℝ)| := le_abs_self _
  have hnonneg : (0 : ℝ) ≤ (2 * K₁ * B : ℝ) + (tethThin : ℝ) + (extraThin : ℝ) / (S_scale : ℝ) := by
    positivity
  rcases h_case with hTN_le | hTTc_le
  · have hTN_ge : (TT_int : ℝ) + (TT_cross : ℝ) - |(TK : ℝ) - (TN : ℝ)| ≤ (TN : ℝ) := by linarith
    have hTT_nn : (0 : ℝ) ≤ (TT_int : ℝ) := Nat.cast_nonneg _
    have hP_nn : (0 : ℝ) ≤ (pairedU : ℝ) := Nat.cast_nonneg _
    push_cast; linarith
  · have habs_nn : (0 : ℝ) ≤ |(TK : ℝ) - (TN : ℝ)| := abs_nonneg _
    have hTT_nn : (0 : ℝ) ≤ (TT_int : ℝ) := Nat.cast_nonneg _
    have hP_nn : (0 : ℝ) ≤ (pairedU : ℝ) := Nat.cast_nonneg _
    push_cast; linarith

private lemma cauchy_schwarz_abs_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ s, |f x|) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun x => |f x|)
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] using h

private lemma sqrt_two_mul_le (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    Real.sqrt (2 * Y * X) ≤ X / 4 + 2 * Y := by
  have hsq : 2 * Y * X ≤ (X / 4 + 2 * Y) ^ 2 := by nlinarith [sq_nonneg (X / 4 - 2 * Y)]
  exact Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩

private lemma log2_two_mul_D_full_out_le {Δ D_full : ℕ} (hΔ : 1 ≤ Δ) (hΔD : Δ ≤ D_full) :
    let s_c := 64 * Nat.clog 2 (2 * Δ)
    let s_teth := 64 * Nat.clog 2 (2 * D_full)
    let c_deg := 2 * (Δ + 1) ^ 3 * (K_rc s_c) ^ 3
    let D_full_out := c_deg + D_full * K_rc s_teth * (Δ + 1) * K_rc s_c
    let c_nabla_sub := 512 * (s_c + 10)
    Nat.log 2 (2 * D_full_out) ≤ c_nabla_sub * Nat.log 2 (2 * D_full) := by
  intro s_c s_teth c_deg D_full_out c_nabla_sub
  set L := Nat.log 2 (2 * D_full)
  have hL_pos : 1 ≤ L := by
    have : 2 ≤ 2 * D_full := by omega
    exact Nat.le_log_of_pow_le (by omega) (by simpa using this)
  have h2D_lt : 2 * D_full < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have hD_le : D_full ≤ 2 ^ L := by rw [pow_succ'] at h2D_lt; omega
  have hclog_le : Nat.clog 2 (2 * D_full) ≤ L + 1 :=
    Nat.clog_le_iff_le_pow (by omega) |>.mpr (le_of_lt h2D_lt)
  have hsc_le : s_c ≤ s_teth := by
    dsimp only [s_c, s_teth]
    exact Nat.mul_le_mul_left 64 (Nat.clog_mono_right 2 (by omega))
  have hst_le : s_teth ≤ 64 * (L + 1) := Nat.mul_le_mul_left 64 hclog_le
  have hKrc_le : ∀ s, K_rc s ≤ 2 ^ (s + 2) := fun s => by
    unfold K_rc
    have hlin : s + 1 ≤ 2 ^ (s + 1) := by
      have := Nat.lt_two_pow_self (n := s + 1); omega
    have h2 : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := by rw [pow_succ']
    omega
  have hKsc : K_rc s_c ≤ 2 ^ (s_c + 2) := hKrc_le s_c
  have hKst : K_rc s_teth ≤ 2 ^ (s_teth + 2) := hKrc_le s_teth
  have hΔ1 : Δ + 1 ≤ 2 ^ (L + 1) := by omega
  have hcdeg_le : c_deg ≤ 2 ^ (1 + 3 * (L + 1) + 3 * (s_c + 2)) := by
    dsimp only [c_deg]
    calc 2 * (Δ + 1) ^ 3 * (K_rc s_c) ^ 3
        ≤ 2 ^ 1 * (2 ^ (L + 1)) ^ 3 * (2 ^ (s_c + 2)) ^ 3 := by gcongr; simp
      _ = 2 ^ (1 + 3 * (L + 1) + 3 * (s_c + 2)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
  have hteth_le : D_full * K_rc s_teth * (Δ + 1) * K_rc s_c ≤
      2 ^ (L + (s_teth + 2) + (L + 1) + (s_c + 2)) := by
    calc D_full * K_rc s_teth * (Δ + 1) * K_rc s_c
        ≤ 2 ^ L * 2 ^ (s_teth + 2) * 2 ^ (L + 1) * 2 ^ (s_c + 2) := by gcongr
      _ = 2 ^ (L + (s_teth + 2) + (L + 1) + (s_c + 2)) := by
          rw [← pow_add, ← pow_add, ← pow_add]
  have hexp1 : 1 + 3 * (L + 1) + 3 * (s_c + 2) ≤ c_nabla_sub * L - 2 := by
    have h : 1 + 3 * (L + 1) + 3 * (s_c + 2) + 2 ≤ c_nabla_sub * L := by dsimp only [c_nabla_sub]; nlinarith
    omega
  have hexp2 : L + (s_teth + 2) + (L + 1) + (s_c + 2) ≤ c_nabla_sub * L - 2 := by
    have h : L + (s_teth + 2) + (L + 1) + (s_c + 2) + 2 ≤ c_nabla_sub * L := by dsimp only [c_nabla_sub]; nlinarith
    omega
  have h2Dout_le : 2 * D_full_out < 2 ^ (c_nabla_sub * L + 1) := by
    have hc1 : c_deg ≤ 2 ^ (c_nabla_sub * L - 2) :=
      le_trans hcdeg_le (Nat.pow_le_pow_right (by omega) hexp1)
    have hc2 : D_full * K_rc s_teth * (Δ + 1) * K_rc s_c ≤ 2 ^ (c_nabla_sub * L - 2) :=
      le_trans hteth_le (Nat.pow_le_pow_right (by omega) hexp2)
    have hsum : 2 * D_full_out ≤ 2 ^ (c_nabla_sub * L) := by
      have hge2 : 2 ≤ c_nabla_sub * L := by dsimp only [c_nabla_sub]; nlinarith
      have hpow_eq : 2 ^ (c_nabla_sub * L) = 4 * 2 ^ (c_nabla_sub * L - 2) := by
        have : c_nabla_sub * L = (c_nabla_sub * L - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      dsimp only [D_full_out]; omega
    have hlt : 2 ^ (c_nabla_sub * L) < 2 ^ (c_nabla_sub * L + 1) := by
      rw [pow_succ']; have := Nat.two_pow_pos (c_nabla_sub * L); omega
    exact lt_of_le_of_lt hsum hlt
  have hlog_lt : Nat.log 2 (2 * D_full_out) < c_nabla_sub * L + 1 :=
    Nat.log_lt_of_lt_pow (by
      have h1 : 0 < K_rc s_c := by unfold K_rc; have := Nat.one_le_two_pow (n := s_c + 1); omega
      have h2 : 0 < c_deg := by dsimp only [c_deg]; positivity
      dsimp only [D_full_out]; omega) h2Dout_le
  omega

/-! ## Section 4: Static Output Host Graph & Degree / Locality Bounds -/

private structure SubCtx (H E μ ϱ Δ D_full : ℕ) where
  hϱ : 1 ≤ ϱ
  hϱμ : ϱ ≤ μ
  hΔ : 1 ≤ Δ
  hΔD : Δ ≤ D_full
  isFrozen : Fin H → Bool
  src : Fin E → Fin H
  dst : Fin E → Fin H
  shift : Fin E → (Fin μ → Bool)
  actInc : Fin H → Fin Δ → Option (Fin E × Bool)
  tethInc : Fin H → Fin D_full → Option (Fin E × Bool)
  hnoFF : ∀ e : Fin E, ¬(isFrozen (src e) = true ∧ isFrozen (dst e) = true)
  hactInc_iff : ∀ v : Fin H, isFrozen v = false →
    ∀ (e : Fin E) (isDst : Bool),
      ((!isFrozen (src e) && !isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
        ∃ idx : Fin Δ, actInc v idx = some (e, isDst)
  hactInc_inj : ∀ v idx₁ idx₂ p, actInc v idx₁ = some p → actInc v idx₂ = some p → idx₁ = idx₂
  htethInc_iff : ∀ v : Fin H,
    ∀ (e : Fin E) (isDst : Bool),
      ((isFrozen (src e) != isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
        ∃ idx : Fin D_full, tethInc v idx = some (e, isDst)
  htethInc_inj : ∀ v idx₁ idx₂ p, tethInc v idx₁ = some p → tethInc v idx₂ = some p → idx₁ = idx₂

private def sAct (Δ : ℕ) : ℕ := 64 * Nat.clog 2 (2 * Δ)
private def sTeth (D_full : ℕ) : ℕ := 64 * Nat.clog 2 (2 * D_full)

namespace SubCtx

variable {H E μ ϱ Δ D_full : ℕ} (C : SubCtx H E μ ϱ Δ D_full)

private def isActEdge (e : Fin E) : Bool := !C.isFrozen (C.src e) && !C.isFrozen (C.dst e)
private def isTether (e : Fin E) : Bool := C.isFrozen (C.src e) != C.isFrozen (C.dst e)

private def highBits (x : Fin μ → Bool) : Fin (μ - ϱ) → Bool := fun j => x ⟨j.1 + ϱ, by have := C.hϱμ; omega⟩
private def lowBits (x : Fin μ → Bool) : Fin ϱ → Bool := fun j => x ⟨j.1, Nat.lt_of_lt_of_le j.2 C.hϱμ⟩
private def joinVec (g : Fin (μ - ϱ) → Bool) (i : Fin ϱ → Bool) : Fin μ → Bool :=
  fun j => if h : j.1 < ϱ then i ⟨j.1, h⟩ else g ⟨j.1 - ϱ, by have := C.hϱμ; omega⟩
private def xOf (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : Fin μ → Bool :=
  C.joinVec (natToBits g.1) (natToBits i.1)
private def shiftHi (e : Fin E) : Fin (2 ^ (μ - ϱ)) := ⟨bitsToNat (C.highBits (C.shift e)), bitsToNat_lt _⟩
private def shiftLo (e : Fin E) : Fin (2 ^ ϱ) := ⟨bitsToNat (C.lowBits (C.shift e)), bitsToNat_lt _⟩

private lemma highBits_joinVec (g : Fin (μ - ϱ) → Bool) (i : Fin ϱ → Bool) :
    C.highBits (C.joinVec g i) = g := by
  funext j; dsimp only [highBits, joinVec]
  rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega

private lemma lowBits_joinVec (g : Fin (μ - ϱ) → Bool) (i : Fin ϱ → Bool) :
    C.lowBits (C.joinVec g i) = i := by
  funext j; dsimp only [lowBits, joinVec]
  rw [dif_pos j.2]

private lemma joinVec_highBits_lowBits (x : Fin μ → Bool) :
    C.joinVec (C.highBits x) (C.lowBits x) = x := by
  funext j; dsimp only [joinVec, highBits, lowBits]
  split_ifs with h
  · rfl
  · congr 1; ext; dsimp; omega

private lemma highBits_xorVec (x y : Fin μ → Bool) :
    C.highBits (xorVec x y) = xorVec (C.highBits x) (C.highBits y) := rfl

private lemma lowBits_xorVec (x y : Fin μ → Bool) :
    C.lowBits (xorVec x y) = xorVec (C.lowBits x) (C.lowBits y) := rfl

private def xOfEquiv : Fin (2 ^ (μ - ϱ)) × Fin (2 ^ ϱ) ≃ (Fin μ → Bool) where
  toFun p := C.xOf p.1 p.2
  invFun x := (⟨bitsToNat (C.highBits x), bitsToNat_lt _⟩, ⟨bitsToNat (C.lowBits x), bitsToNat_lt _⟩)
  left_inv p := by
    ext
    · dsimp [xOf]; rw [C.highBits_joinVec, bitsToNat_natToBits p.1.2]
    · dsimp [xOf]; rw [C.lowBits_joinVec, bitsToNat_natToBits p.2.2]
  right_inv x := by
    dsimp [xOf]; rw [natToBits_bitsToNat, natToBits_bitsToNat, C.joinVec_highBits_lowBits]

private lemma xOf_xor_shift (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) (e : Fin E) :
    xorVec (C.xOf g i) (C.shift e) =
      C.xOf ⟨g.1 ^^^ (C.shiftHi e).1, Nat.xor_lt_two_pow g.2 (C.shiftHi e).2⟩
            ⟨i.1 ^^^ (C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (C.shiftLo e).2⟩ := by
  apply C.xOfEquiv.symm.injective
  ext
  · simp only [xOfEquiv, Equiv.coe_fn_symm_mk, xOf, C.highBits_xorVec, C.highBits_joinVec,
      bitsToNat_xorVec, bitsToNat_natToBits g.2, shiftHi]
    exact (bitsToNat_natToBits (Nat.xor_lt_two_pow g.2 (C.shiftHi e).2)).symm
  · simp only [xOfEquiv, Equiv.coe_fn_symm_mk, xOf, C.lowBits_xorVec, C.lowBits_joinVec,
      bitsToNat_xorVec, bitsToNat_natToBits i.2, shiftLo]
    exact (bitsToNat_natToBits (Nat.xor_lt_two_pow i.2 (C.shiftLo e).2)).symm

private def mkHostPos (v : Fin H) (sl : ℕ) : Fin (3 * 2 ^ ϱ * H) :=
  ⟨v.1 * (3 * 2 ^ ϱ) + min sl (3 * 2 ^ ϱ - 1), by
    have hr : 0 < 3 * 2 ^ ϱ := Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)
    have hmin : min sl (3 * 2 ^ ϱ - 1) < 3 * 2 ^ ϱ :=
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hr Nat.zero_lt_one)
    have h1 : v.1 * (3 * 2 ^ ϱ) + min sl (3 * 2 ^ ϱ - 1) < (v.1 + 1) * (3 * 2 ^ ϱ) :=
      Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hmin (v.1 * (3 * 2 ^ ϱ))) (Nat.add_one_mul v.1 (3 * 2 ^ ϱ)).symm
    have h2 : (v.1 + 1) * (3 * 2 ^ ϱ) ≤ H * (3 * 2 ^ ϱ) := Nat.mul_le_mul_right _ v.2
    exact Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le h1 h2) (Nat.mul_comm H (3 * 2 ^ ϱ))⟩

private def originPos (v' : Fin (3 * 2 ^ ϱ * H)) : Fin H :=
  ⟨v'.1 / (3 * 2 ^ ϱ), Nat.div_lt_of_lt_mul v'.2⟩

private lemma originPos_mkHostPos (v : Fin H) (sl : ℕ) :
    originPos (H := H) (ϱ := ϱ) (mkHostPos (H := H) (ϱ := ϱ) v sl) = v := by
  ext; dsimp only [originPos, mkHostPos]
  have hr : 0 < 3 * 2 ^ ϱ := Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)
  have hmin : min sl (3 * 2 ^ ϱ - 1) < 3 * 2 ^ ϱ :=
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hr Nat.zero_lt_one)
  rw [Nat.mul_comm v.1 (3 * 2 ^ ϱ), Nat.mul_add_div hr, Nat.div_eq_of_lt hmin, add_zero]

private lemma mkHostPos_inj {v₁ v₂ : Fin H} {sl₁ sl₂ : ℕ}
    (h1 : sl₁ < 3 * 2 ^ ϱ) (h2 : sl₂ < 3 * 2 ^ ϱ)
    (heq : mkHostPos (H := H) (ϱ := ϱ) v₁ sl₁ = mkHostPos (H := H) (ϱ := ϱ) v₂ sl₂) : v₁ = v₂ ∧ sl₁ = sl₂ := by
  have hv : v₁ = v₂ := by
    have := congrArg (originPos (H := H) (ϱ := ϱ)) heq
    rwa [originPos_mkHostPos, originPos_mkHostPos] at this
  subst hv
  have hval := congrArg Fin.val heq
  dsimp only [mkHostPos] at hval
  have hm1 : min sl₁ (3 * 2 ^ ϱ - 1) = sl₁ := Nat.min_eq_left (by omega)
  have hm2 : min sl₂ (3 * 2 ^ ϱ - 1) = sl₂ := Nat.min_eq_left (by omega)
  rw [hm1, hm2] at hval
  exact ⟨rfl, by omega⟩

private def stepAct1 (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    (st : Fin H × ℕ × (Fin (μ - ϱ) → Bool))
    (optA : Option (Fin Δ)) (rc : Fin (K_rc (sAct Δ))) :
    Option (Fin H × ℕ × (Fin (μ - ϱ) → Bool)) :=
  let v := st.1; let sl := st.2.1; let sh := st.2.2
  if C.isFrozen v = true ∨ !(sl < 2 * 2 ^ ϱ - 1) then none
  else match optA with
  | none => if rc.1 = 0 then some (v, sl, sh) else none
  | some aIdx =>
      match C.actInc v aIdx with
      | none => none
      | some (e, isDst) =>
          let v' := if isDst then C.src e else C.dst e
          match applyRelCode ϱ (sAct Δ) (depthOfSlot sl) (prefixOfSlot sl)
              (αPerm (C.shiftLo e)).1 rc.1 with
          | none => none
          | some (j', p') =>
              if j' ≤ ϱ ∧ p' < 2 ^ j' then
                some (v', colSlot j' p', xorVec sh (C.highBits (C.shift e)))
              else none

private lemma stepAct1_preserves_active (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    {st st' : Fin H × ℕ × (Fin (μ - ϱ) → Bool)} {optA : Option (Fin Δ)} {rc : Fin (K_rc (sAct Δ))}
    (h : C.stepAct1 αPerm st optA rc = some st') :
    C.isFrozen st.1 = false ∧ st.2.1 < 2 * 2 ^ ϱ - 1 ∧
    C.isFrozen st'.1 = false ∧ st'.2.1 < 2 * 2 ^ ϱ - 1 ∧
    (st'.1 = st.1 ∨ ∃ e : Fin E, (C.src e = st.1 ∧ C.dst e = st'.1) ∨ (C.dst e = st.1 ∧ C.src e = st'.1)) := by
  dsimp only [stepAct1] at h
  by_cases hbad : C.isFrozen st.1 = true ∨ (!decide (st.2.1 < 2 * 2 ^ ϱ - 1)) = true
  · rw [if_pos hbad] at h; cases h
  · rw [if_neg hbad] at h; push Not at hbad
    have hfr : C.isFrozen st.1 = false := Bool.eq_false_iff.mpr hbad.1
    have hsl : st.2.1 < 2 * 2 ^ ϱ - 1 := by
      by_contra hlt; exact hbad.2 (by simp [hlt])
    cases optA with
    | none =>
      dsimp only at h
      by_cases hrc : rc.1 = 0
      · rw [if_pos hrc] at h; cases h; exact ⟨hfr, hsl, hfr, hsl, Or.inl rfl⟩
      · rw [if_neg hrc] at h; cases h
    | some aIdx =>
      dsimp only at h
      cases hinc : C.actInc st.1 aIdx with
      | none => rw [hinc] at h; cases h
      | some p =>
        rw [hinc] at h; dsimp only at h
        have hact := (C.hactInc_iff st.1 hfr p.1 p.2).mpr ⟨aIdx, hinc⟩
        cases hrc : applyRelCode ϱ (sAct Δ) (depthOfSlot st.2.1) (prefixOfSlot st.2.1)
            (αPerm (C.shiftLo p.1)).1 rc.1 with
        | none => rw [hrc] at h; cases h
        | some jp =>
          rw [hrc] at h; dsimp only at h
          by_cases hjp : jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1
          · rw [if_pos hjp] at h; cases h
            have hact1 : C.isFrozen (C.src p.1) = false ∧ C.isFrozen (C.dst p.1) = false := by
              have ha := hact.1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha; exact ha
            have hfr' : C.isFrozen (if p.2 = true then C.src p.1 else C.dst p.1) = false := by
              cases p.2 <;> simp [hact1]
            have hnbr : ∃ e : Fin E,
                (C.src e = st.1 ∧ C.dst e = (if p.2 = true then C.src p.1 else C.dst p.1)) ∨
                (C.dst e = st.1 ∧ C.src e = (if p.2 = true then C.src p.1 else C.dst p.1)) := by
              refine ⟨p.1, ?_⟩
              cases hp2 : p.2
              · simp only [hp2, Bool.false_eq_true, ↓reduceIte] at hact ⊢
                exact Or.inl ⟨hact.2, trivial⟩
              · simp only [hp2, ↓reduceIte] at hact ⊢
                exact Or.inr ⟨hact.2, trivial⟩
            exact ⟨hfr, hsl, hfr', colSlot_lt hjp.1 hjp.2, Or.inr hnbr⟩
          · rw [if_neg hjp] at h; cases h

private lemma card_stepAct1_preimage_le (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    (v₂ : Fin H) (sl₂ : ℕ) (_hsl₂ : sl₂ < 2 * 2 ^ ϱ - 1) :
    (Finset.univ.filter fun t : Fin H × Fin (2 * 2 ^ ϱ) × Option (Fin Δ) × Fin (K_rc (sAct Δ)) =>
      ∃ sh', C.stepAct1 αPerm (t.1, t.2.1.1, fun _ => false) t.2.2.1 t.2.2.2 = some (v₂, sl₂, sh')).card ≤
    (Δ + 1) * K_rc (sAct Δ) := by
  let S := Finset.univ.filter fun t : Fin H × Fin (2 * 2 ^ ϱ) × Option (Fin Δ) × Fin (K_rc (sAct Δ)) =>
    ∃ sh', C.stepAct1 αPerm (t.1, t.2.1.1, fun _ => false) t.2.2.1 t.2.2.2 = some (v₂, sl₂, sh')
  change S.card ≤ _
  let S0 := S.filter fun t => t.2.2.1.isNone
  let S1 := S.filter fun t => !t.2.2.1.isNone
  have hsplit : S0.card + S1.card = S.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun t => t.2.2.1.isNone = true)
    rw [← h]; congr 2
    ext t; simp only [S1, Finset.mem_filter]; cases t.2.2.1 <;> simp
  have hS0 : S0.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun t₁ h₁ t₂ h₂ => ?_
    simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rcases t₁ with ⟨v₁a, sl₁a, oa₁, rc₁⟩; rcases t₂ with ⟨v₁b, sl₁b, oa₂, rc₂⟩
    dsimp only at h₁ h₂
    cases oa₁ <;> try (simp at h₁)
    cases oa₂ <;> try (simp at h₂)
    rcases h₁ with ⟨sh₁, h₁s⟩; rcases h₂ with ⟨sh₂, h₂s⟩
    dsimp only [stepAct1] at h₁s h₂s
    by_cases hb1 : C.isFrozen v₁a = true ∨ (!decide (sl₁a.1 < 2 * 2 ^ ϱ - 1)) = true
    · rw [if_pos hb1] at h₁s; cases h₁s
    rw [if_neg hb1] at h₁s
    have hrc1 : rc₁.1 = 0 := by by_contra hn; rw [if_neg hn] at h₁s; cases h₁s
    rw [if_pos hrc1] at h₁s
    by_cases hb2 : C.isFrozen v₁b = true ∨ (!decide (sl₁b.1 < 2 * 2 ^ ϱ - 1)) = true
    · rw [if_pos hb2] at h₂s; cases h₂s
    rw [if_neg hb2] at h₂s
    have hrc2 : rc₂.1 = 0 := by by_contra hn; rw [if_neg hn] at h₂s; cases h₂s
    rw [if_pos hrc2] at h₂s
    have h1 := Option.some.inj h₁s; have h2 := Option.some.inj h₂s
    have hv : v₁a = v₁b := (congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm
    have hsl : sl₁a = sl₁b := Fin.ext ((congrArg (fun p => p.2.1) h1).trans (congrArg (fun p => p.2.1) h2).symm)
    exact Prod.ext hv (Prod.ext hsl (Prod.ext rfl (Fin.ext (hrc1.trans hrc2.symm))))
  have hS1 : S1.card ≤ Δ * K_rc (sAct Δ) := by
    by_cases hfr₂ : C.isFrozen v₂ = true
    · have hemp : S1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht => by
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rcases ht.1 with ⟨sh', hs⟩
        have hpr := C.stepAct1_preserves_active αPerm hs
        rw [hfr₂] at hpr; cases hpr.2.2.1
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have hfr₂f : C.isFrozen v₂ = false := Bool.eq_false_iff.mpr hfr₂
      let S1_by (rIdx : Fin Δ) := S1.filter fun t =>
        match t.2.2.1 with
        | none => False
        | some aIdx =>
            match C.actInc t.1 aIdx, C.actInc v₂ rIdx with
            | some (e₁, b₁), some (e₂, b₂) => e₁ = e₂ ∧ b₁ = !b₂
            | _, _ => False
      have hcov : S1 ⊆ Finset.univ.biUnion S1_by := by
        intro t ht
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S1_by, Finset.mem_filter]
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rcases t with ⟨v₁, sl₁, oa, rc⟩; dsimp only at ht ⊢
        cases oa with
        | none => simp at ht
        | some aIdx =>
          rcases ht.1 with ⟨sh', hs⟩
          have hpr := C.stepAct1_preserves_active αPerm hs
          have hs_orig := hs
          dsimp only [stepAct1] at hs
          by_cases hbad : C.isFrozen v₁ = true ∨ (!decide (sl₁.1 < 2 * 2 ^ ϱ - 1)) = true
          · rw [if_pos hbad] at hs; cases hs
          · rw [if_neg hbad] at hs
            cases hinc : C.actInc v₁ aIdx with
            | none => rw [hinc] at hs; cases hs
            | some ep =>
              rw [hinc] at hs; dsimp only at hs
              cases hrc : applyRelCode ϱ (sAct Δ) (depthOfSlot sl₁.1) (prefixOfSlot sl₁.1)
                  (αPerm (C.shiftLo ep.1)).1 rc.1 with
              | none => rw [hrc] at hs; cases hs
              | some jp =>
                rw [hrc] at hs; dsimp only at hs
                by_cases hjp : jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1
                · rw [if_pos hjp] at hs
                  have hv₂eq : (if ep.2 = true then C.src ep.1 else C.dst ep.1) = v₂ := by
                    have := Option.some.inj hs; exact congrArg Prod.fst this
                  have hact := (C.hactInc_iff v₁ hpr.1 ep.1 ep.2).mpr ⟨aIdx, hinc⟩
                  have hrev_cond : (!C.isFrozen (C.src ep.1) && !C.isFrozen (C.dst ep.1)) = true ∧
                      (if !ep.2 then C.dst ep.1 = v₂ else C.src ep.1 = v₂) := by
                    refine ⟨hact.1, ?_⟩
                    cases hep : ep.2 <;> simp [hep] at hv₂eq ⊢ <;> exact hv₂eq
                  obtain ⟨rIdx, hrIdx⟩ := (C.hactInc_iff v₂ hfr₂f ep.1 (!ep.2)).mp hrev_cond
                  refine ⟨rIdx, ?_, ?_⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨sh', hs_orig⟩⟩, ht.2⟩
                  · dsimp only; rw [hinc, hrIdx]; exact ⟨rfl, by cases ep.2 <;> rfl⟩
                · rw [if_neg hjp] at hs; cases hs
      have hcard_le : S1.card ≤ ∑ rIdx : Fin Δ, (S1_by rIdx).card :=
        le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
      refine le_trans hcard_le ?_
      have hbound : ∀ rIdx : Fin Δ, (S1_by rIdx).card ≤ K_rc (sAct Δ) := fun rIdx => by
        cases hr : C.actInc v₂ rIdx with
        | none =>
          have hemp : S1_by rIdx = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht => by
            simp only [S1_by, Finset.mem_filter, hr] at ht
            rcases t with ⟨v₁, sl₁, oa, rc⟩; dsimp only at ht
            cases oa with
            | none => exact ht.2
            | some aIdx => dsimp only at ht; cases hinc : C.actInc v₁ aIdx <;> simp [hinc] at ht
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
        | some ep₂ =>
          let j₂ := depthOfSlot sl₂; let p₂ := prefixOfSlot sl₂
          refine le_trans (Finset.card_le_card_of_injOn
            (fun t => (t.2.1, t.2.2.2)) ?_ ?_)
            (card_applyRelCode_preimage_le ϱ (sAct Δ) j₂ p₂ (αPerm (C.shiftLo ep₂.1)).1)
          · intro ⟨v₁, sl₁, oa, rc⟩ ht
            simp only [Finset.mem_coe, S1_by, S1, S, Finset.mem_filter, Finset.mem_univ, true_and, hr] at ht ⊢
            cases oa with
            | none => exact ht.2.elim
            | some aIdx =>
              dsimp only at ht
              rcases ht.1.1 with ⟨sh', hs⟩
              have hpr := C.stepAct1_preserves_active αPerm hs
              dsimp only [stepAct1] at hs
              by_cases hbad : C.isFrozen v₁ = true ∨ (!decide (sl₁.1 < 2 * 2 ^ ϱ - 1)) = true
              · rw [if_pos hbad] at hs; cases hs
              · rw [if_neg hbad] at hs
                cases hinc : C.actInc v₁ aIdx with
                | none => rw [hinc] at hs; cases hs
                | some ep₁ =>
                  rw [hinc] at hs ht; dsimp only at hs ht
                  have he12 : ep₁.1 = ep₂.1 := ht.2.1
                  cases hrc : applyRelCode ϱ (sAct Δ) (depthOfSlot sl₁.1) (prefixOfSlot sl₁.1)
                      (αPerm (C.shiftLo ep₁.1)).1 rc.1 with
                  | none => rw [hrc] at hs; cases hs
                  | some jp =>
                    rw [hrc] at hs; dsimp only at hs
                    by_cases hjp : jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1
                    · rw [if_pos hjp] at hs
                      have hsl_eq : colSlot jp.1 jp.2 = sl₂ := by
                        have := Option.some.inj hs; exact congrArg (fun p => p.2.1) this
                      have hj_eq : jp.1 = j₂ := by
                        dsimp only [j₂]; rw [← hsl_eq, depthOfSlot_colSlot hjp.2]
                      have hp_eq : jp.2 = p₂ := by
                        dsimp only [p₂]; rw [← hsl_eq, prefixOfSlot_colSlot hjp.2]
                      refine ⟨hpr.2.1, ?_⟩
                      rw [← he12, hrc]; exact congrArg some (Prod.ext hj_eq hp_eq)
                    · rw [if_neg hjp] at hs; cases hs
          · intro ⟨v₁a, sl₁a, oa₁, rc₁⟩ h₁ ⟨v₁b, sl₁b, oa₂, rc₂⟩ h₂ hEq
            simp only [Finset.mem_coe, S1_by, S1, S, Finset.mem_filter, Finset.mem_univ, true_and, hr] at h₁ h₂
            have hsl : sl₁a = sl₁b := congrArg Prod.fst hEq
            have hrc : rc₁ = rc₂ := congrArg Prod.snd hEq
            cases oa₁ with
            | none => exact h₁.2.elim
            | some a₁ =>
              cases oa₂ with
              | none => exact h₂.2.elim
              | some a₂ =>
                dsimp only at h₁ h₂
                rcases h₁.1.1 with ⟨_, hs₁⟩; rcases h₂.1.1 with ⟨_, hs₂⟩
                have hpr₁ := C.stepAct1_preserves_active αPerm hs₁
                have hpr₂ := C.stepAct1_preserves_active αPerm hs₂
                cases hinc₁ : C.actInc v₁a a₁ with
                | none => rw [hinc₁] at h₁; exact h₁.2.elim
                | some ep₁a =>
                  cases hinc₂ : C.actInc v₁b a₂ with
                  | none => rw [hinc₂] at h₂; exact h₂.2.elim
                  | some ep₁b =>
                    rw [hinc₁] at h₁; rw [hinc₂] at h₂; dsimp only at h₁ h₂
                    have heq_ep : ep₁a = ep₁b := Prod.ext (h₁.2.1.trans h₂.2.1.symm) (h₁.2.2.trans h₂.2.2.symm)
                    have hact₁ := (C.hactInc_iff v₁a hpr₁.1 ep₁a.1 ep₁a.2).mpr ⟨a₁, hinc₁⟩
                    have hact₂ := (C.hactInc_iff v₁b hpr₂.1 ep₁b.1 ep₁b.2).mpr ⟨a₂, hinc₂⟩
                    have hv_eq : v₁a = v₁b := by
                      rw [heq_ep] at hact₁
                      cases hb : ep₁b.2 <;> simp [hb] at hact₁ hact₂ <;> exact hact₁.2.symm.trans hact₂.2
                    subst hv_eq; rw [heq_ep] at hinc₁
                    have ha_eq : a₁ = a₂ := C.hactInc_inj v₁a a₁ a₂ ep₁b hinc₁ hinc₂
                    exact Prod.ext rfl (Prod.ext hsl (Prod.ext (congrArg some ha_eq) hrc))
      calc ∑ rIdx : Fin Δ, (S1_by rIdx).card
          ≤ ∑ _rIdx : Fin Δ, K_rc (sAct Δ) := Finset.sum_le_sum fun rIdx _ => hbound rIdx
        _ = Δ * K_rc (sAct Δ) := by simp
  have h1 : 1 ≤ K_rc (sAct Δ) := by unfold K_rc; have := Nat.one_le_two_pow (n := sAct Δ + 1); omega
  nlinarith

private lemma applyRelCode_valid {ϱ sMax j₁ p₁ τ_lo rc j₂ p₂ : ℕ}
    (hj₁ : j₁ ≤ ϱ) (hp₁ : p₁ < 2 ^ j₁) (hτ : τ_lo < 2 ^ ϱ)
    (h : applyRelCode ϱ sMax j₁ p₁ τ_lo rc = some (j₂, p₂)) :
    j₂ ≤ ϱ ∧ p₂ < 2 ^ j₂ := by
  unfold applyRelCode at h
  by_cases hle : rc ≤ sMax
  · rw [if_pos hle] at h
    by_cases hrcj : rc ≤ j₁
    · rw [if_pos hrcj] at h
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      refine ⟨by omega, ?_⟩
      have hτs : τ_lo >>> (ϱ - j₁) < 2 ^ j₁ := by
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_lt_of_lt_mul
        have hpow : 2 ^ (ϱ - j₁) * 2 ^ j₁ = 2 ^ ϱ := by rw [← pow_add]; congr 1; omega
        rw [hpow]; exact hτ
      have hxor : p₁ ^^^ (τ_lo >>> (ϱ - j₁)) < 2 ^ j₁ := Nat.xor_lt_two_pow hp₁ hτs
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_lt_of_lt_mul
      have hpow : 2 ^ rc * 2 ^ (j₁ - rc) = 2 ^ j₁ := by rw [← pow_add]; congr 1; omega
      rw [hpow]; exact hxor
    · rw [if_neg hrcj] at h; cases h
  · rw [if_neg hle] at h; dsimp only at h
    set m := rc - (sMax + 1) + 2
    set d := Nat.log 2 m
    set q := m - 2 ^ d
    by_cases hcond : 1 ≤ d ∧ d ≤ sMax ∧ j₁ + d ≤ ϱ
    · rw [if_pos hcond] at h
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      refine ⟨hcond.2.2, ?_⟩
      have hm_lt : m < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by omega) m
      have h2d_le : 2 ^ d ≤ m := Nat.pow_log_le_self 2 (by omega)
      have hq_lt : q < 2 ^ d := by rw [pow_succ'] at hm_lt; omega
      have hshl : p₁ <<< d < 2 ^ (j₁ + d) := by
        rw [Nat.shiftLeft_eq, pow_add]; exact Nat.mul_lt_mul_of_pos_right hp₁ (Nat.two_pow_pos d)
      have hq_lt' : q < 2 ^ (j₁ + d) := lt_of_lt_of_le hq_lt (Nat.pow_le_pow_right (by omega) (by omega))
      have hτs : τ_lo >>> (ϱ - (j₁ + d)) < 2 ^ (j₁ + d) := by
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_lt_of_lt_mul
        have hpow : 2 ^ (ϱ - (j₁ + d)) * 2 ^ (j₁ + d) = 2 ^ ϱ := by rw [← pow_add]; congr 1; omega
        rw [hpow]; exact hτ
      exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hshl hq_lt') hτs
    · rw [if_neg hcond] at h; cases h

private lemma stepAct1_shift_independent (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    (v₁ : Fin H) (sl₁ : ℕ) (sh₁ sh₂ : Fin (μ - ϱ) → Bool)
    (optA : Option (Fin Δ)) (rc : Fin (K_rc (sAct Δ)))
    {v₂ : Fin H} {sl₂ : ℕ} {sh₁' : Fin (μ - ϱ) → Bool}
    (h : C.stepAct1 αPerm (v₁, sl₁, sh₁) optA rc = some (v₂, sl₂, sh₁')) :
    C.stepAct1 αPerm (v₁, sl₁, sh₂) optA rc = some (v₂, sl₂, xorVec sh₂ (xorVec sh₁ sh₁')) := by
  dsimp only [stepAct1] at h ⊢
  by_cases hbad : C.isFrozen v₁ = true ∨ (!decide (sl₁ < 2 * 2 ^ ϱ - 1)) = true
  · rw [if_pos hbad] at h; cases h
  rw [if_neg hbad] at h ⊢
  cases optA with
  | none =>
    dsimp only at h ⊢
    by_cases hrc : rc.1 = 0
    · rw [if_pos hrc] at h ⊢
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      congr 1; refine Prod.ext rfl (Prod.ext rfl ?_)
      funext j; simp [xorVec]
    · rw [if_neg hrc] at h; cases h
  | some aIdx =>
    dsimp only at h ⊢
    cases hinc : C.actInc v₁ aIdx with
    | none => rw [hinc] at h; cases h
    | some ep =>
      rw [hinc] at h; dsimp only at h ⊢
      cases hrc : applyRelCode ϱ (sAct Δ) (depthOfSlot sl₁) (prefixOfSlot sl₁)
          (αPerm (C.shiftLo ep.1)).1 rc.1 with
      | none => rw [hrc] at h; cases h
      | some jp =>
        rw [hrc] at h; dsimp only at h ⊢
        by_cases hjp : jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1
        · rw [if_pos hjp] at h ⊢
          rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          congr 1; refine Prod.ext rfl (Prod.ext rfl ?_)
          funext j; simp only [xorVec]; cases sh₁ j <;> cases sh₂ j <;> cases C.highBits (C.shift ep.1) j <;> rfl
        · rw [if_neg hjp] at h; cases h

private lemma stepAct1_of_edge (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    {v₁ : Fin H} (hfr₁ : C.isFrozen v₁ = false) {j₁ j₂ a₁ : ℕ}
    (hj₁ : j₁ ≤ ϱ) (hj₂ : j₂ ≤ ϱ) (ha₁ : a₁ < 2 ^ ϱ)
    (hdiff₁ : j₁ ≤ j₂ + sAct Δ) (hdiff₂ : j₂ ≤ j₁ + sAct Δ)
    {aIdx : Fin Δ} {e : Fin E} {isDst : Bool} (hinc : C.actInc v₁ aIdx = some (e, isDst))
    (sh : Fin (μ - ϱ) → Bool) :
    let τ := (αPerm (C.shiftLo e)).1
    let p₁ := a₁ >>> (ϱ - j₁)
    let p₂ := (a₁ ^^^ τ) >>> (ϱ - j₂)
    let rc : Fin (K_rc (sAct Δ)) := ⟨relCodeOf ϱ (sAct Δ) j₁ j₂ p₂ τ, relCodeOf_lt_K_rc hdiff₁ hdiff₂⟩
    C.stepAct1 αPerm (v₁, colSlot j₁ p₁, sh) (some aIdx) rc =
      some (if isDst then C.src e else C.dst e, colSlot j₂ p₂, xorVec sh (C.highBits (C.shift e))) := by
  intro τ p₁ p₂ rc
  have hp₁ : p₁ < 2 ^ j₁ := by
    dsimp only [p₁]; rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    have hpow : 2 ^ (ϱ - j₁) * 2 ^ j₁ = 2 ^ ϱ := by rw [← pow_add]; congr 1; omega
    rw [hpow]; exact ha₁
  have hp₂ : p₂ < 2 ^ j₂ := by
    dsimp only [p₂]; rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    have hpow : 2 ^ (ϱ - j₂) * 2 ^ j₂ = 2 ^ ϱ := by rw [← pow_add]; congr 1; omega
    rw [hpow]; exact Nat.xor_lt_two_pow ha₁ (αPerm (C.shiftLo e)).2
  have hsl₁ : colSlot j₁ p₁ < 2 * 2 ^ ϱ - 1 := colSlot_lt hj₁ hp₁
  have hbad : ¬(C.isFrozen v₁ = true ∨ (!decide (colSlot j₁ p₁ < 2 * 2 ^ ϱ - 1)) = true) := by
    simp [hfr₁, hsl₁]
  dsimp only [stepAct1]
  rw [if_neg hbad, hinc]
  dsimp only
  rw [depthOfSlot_colSlot hp₁, prefixOfSlot_colSlot hp₁]
  have hrc_eq : applyRelCode ϱ (sAct Δ) j₁ p₁ τ rc.1 = some (j₂, p₂) :=
    applyRelCode_relCodeOf hj₁ hj₂ hdiff₁ hdiff₂
  rw [hrc_eq]; dsimp only
  rw [if_pos ⟨hj₂, hp₂⟩]

private lemma stepAct1_stay (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    {v : Fin H} (hfr : C.isFrozen v = false) {sl : ℕ} (hsl : sl < 2 * 2 ^ ϱ - 1)
    (sh : Fin (μ - ϱ) → Bool) :
    C.stepAct1 αPerm (v, sl, sh) none ⟨0, by unfold K_rc; have := Nat.one_le_two_pow (n := sAct Δ + 1); omega⟩ =
      some (v, sl, sh) := by
  dsimp only [stepAct1]
  have hbad : ¬(C.isFrozen v = true ∨ (!decide (sl < 2 * 2 ^ ϱ - 1)) = true) := by simp [hfr, hsl]
  rw [if_neg hbad]; simp

/-! ### 3-Step Active Walks and Frozen-to-Active Tether Walks -/

private abbrev ActStepKey (Δ : ℕ) := Option (Fin Δ) × Fin (K_rc (sAct Δ))

private def evalAct3 (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    (v₀ : Fin H) (sl₀ : Fin (2 * 2 ^ ϱ))
    (k1 k2 k3 : ActStepKey Δ) : Option (Fin H × ℕ × (Fin (μ - ϱ) → Bool)) :=
  match C.stepAct1 αPerm (v₀, sl₀.1, fun _ => false) k1.1 k1.2 with
  | none => none
  | some st1 =>
    match C.stepAct1 αPerm st1 k2.1 k2.2 with
    | none => none
    | some st2 => C.stepAct1 αPerm st2 k3.1 k3.2

private def stepTeth1 (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    (v_f : Fin H) (sl_f : ℕ) (tIdx : Fin D_full) (rc_t : Fin (K_rc (sTeth D_full))) :
    Option (Fin H × ℕ × (Fin (μ - ϱ) → Bool)) :=
  if C.isFrozen v_f = false ∨ !(sl_f < 2 * 2 ^ ϱ - 1) then none
  else match C.tethInc v_f tIdx with
  | none => none
  | some (e, isDst) =>
    let v_a0 := if isDst then C.src e else C.dst e
    match applyRelCode ϱ (sTeth D_full) (depthOfSlot sl_f) (prefixOfSlot sl_f)
        (αPerm (C.shiftLo e)).1 rc_t.1 with
    | none => none
    | some (j', p') =>
      if j' ≤ ϱ ∧ p' < 2 ^ j' then
        some (v_a0, colSlot j' p', C.highBits (C.shift e))
      else none

private def evalTeth (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    (v_f : Fin H) (sl_f : Fin (2 * 2 ^ ϱ))
    (tIdx : Fin D_full) (rc_t : Fin (K_rc (sTeth D_full)))
    (kA : ActStepKey Δ) : Option (Fin H × ℕ × (Fin (μ - ϱ) → Bool)) :=
  match C.stepTeth1 αPerm v_f sl_f.1 tIdx rc_t with
  | none => none
  | some st1 => C.stepAct1 αPerm st1 kA.1 kA.2

private lemma stepTeth1_spec (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    {v_f : Fin H} {sl_f : ℕ} {tIdx : Fin D_full} {rc_t : Fin (K_rc (sTeth D_full))}
    {st : Fin H × ℕ × (Fin (μ - ϱ) → Bool)}
    (h : C.stepTeth1 αPerm v_f sl_f tIdx rc_t = some st) :
    C.isFrozen v_f = true ∧ sl_f < 2 * 2 ^ ϱ - 1 ∧
    C.isFrozen st.1 = false ∧ st.2.1 < 2 * 2 ^ ϱ - 1 ∧
    ∃ e : Fin E, (C.src e = v_f ∧ C.dst e = st.1) ∨ (C.dst e = v_f ∧ C.src e = st.1) := by
  dsimp only [stepTeth1] at h
  by_cases hbad : C.isFrozen v_f = false ∨ (!decide (sl_f < 2 * 2 ^ ϱ - 1)) = true
  · rw [if_pos hbad] at h; cases h
  rw [if_neg hbad] at h; push Not at hbad
  have hfr : C.isFrozen v_f = true := Bool.eq_true_of_not_eq_false hbad.1
  have hsl : sl_f < 2 * 2 ^ ϱ - 1 := by
    by_contra hlt; exact hbad.2 (by simp [hlt])
  cases hinc : C.tethInc v_f tIdx with
  | none => rw [hinc] at h; cases h
  | some ep =>
    rw [hinc] at h; dsimp only at h
    have hteth := (C.htethInc_iff v_f ep.1 ep.2).mpr ⟨tIdx, hinc⟩
    cases hrc : applyRelCode ϱ (sTeth D_full) (depthOfSlot sl_f) (prefixOfSlot sl_f)
        (αPerm (C.shiftLo ep.1)).1 rc_t.1 with
    | none => rw [hrc] at h; cases h
    | some jp =>
      rw [hrc] at h; dsimp only at h
      by_cases hjp : jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1
      · rw [if_pos hjp] at h; cases h
        have hfr_other : C.isFrozen (if ep.2 = true then C.src ep.1 else C.dst ep.1) = false := by
          have ht1 := hteth.1
          cases hb : ep.2
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hteth ⊢
            rw [hteth.2, hfr] at ht1; cases hd : C.isFrozen (C.dst ep.1) <;> simp [hd] at ht1 ⊢
          · simp only [hb, ↓reduceIte] at hteth ⊢
            rw [hteth.2, hfr] at ht1; cases hs : C.isFrozen (C.src ep.1) <;> simp [hs] at ht1 ⊢
        have hnbr : ∃ e : Fin E, (C.src e = v_f ∧ C.dst e = (if ep.2 = true then C.src ep.1 else C.dst ep.1)) ∨
            (C.dst e = v_f ∧ C.src e = (if ep.2 = true then C.src ep.1 else C.dst ep.1)) := by
          refine ⟨ep.1, ?_⟩
          cases hb : ep.2
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hteth ⊢; exact Or.inl ⟨hteth.2, trivial⟩
          · simp only [hb, ↓reduceIte] at hteth ⊢; exact Or.inr ⟨hteth.2, trivial⟩
        exact ⟨hfr, hsl, hfr_other, colSlot_lt hjp.1 hjp.2, hnbr⟩
      · rw [if_neg hjp] at h; cases h

private lemma card_stepTeth1_preimage_le (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    (v_a : Fin H) (sl_a : ℕ) :
    (Finset.univ.filter fun t : Fin H × Fin (2 * 2 ^ ϱ) × Fin D_full × Fin (K_rc (sTeth D_full)) =>
      ∃ sh', C.stepTeth1 αPerm t.1 t.2.1.1 t.2.2.1 t.2.2.2 = some (v_a, sl_a, sh')).card ≤
    D_full * K_rc (sTeth D_full) := by
  let S := Finset.univ.filter fun t : Fin H × Fin (2 * 2 ^ ϱ) × Fin D_full × Fin (K_rc (sTeth D_full)) =>
    ∃ sh', C.stepTeth1 αPerm t.1 t.2.1.1 t.2.2.1 t.2.2.2 = some (v_a, sl_a, sh')
  change S.card ≤ _
  let S_by (rIdx : Fin D_full) := S.filter fun t =>
    match C.tethInc t.1 t.2.2.1, C.tethInc v_a rIdx with
    | some (e₁, b₁), some (e₂, b₂) => e₁ = e₂ ∧ b₁ = !b₂
    | _, _ => False
  have hcov : S ⊆ Finset.univ.biUnion S_by := by
    intro ⟨v_f, sl_f, tIdx, rc_t⟩ ht
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S_by, Finset.mem_filter]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨sh', hs⟩
    have hs_orig := hs
    dsimp only [stepTeth1] at hs
    by_cases hbad : C.isFrozen v_f = false ∨ (!decide (sl_f.1 < 2 * 2 ^ ϱ - 1)) = true
    · rw [if_pos hbad] at hs; cases hs
    rw [if_neg hbad] at hs
    cases hinc : C.tethInc v_f tIdx with
    | none => rw [hinc] at hs; cases hs
    | some ep =>
      rw [hinc] at hs; dsimp only at hs
      cases hrc : applyRelCode ϱ (sTeth D_full) (depthOfSlot sl_f.1) (prefixOfSlot sl_f.1)
          (αPerm (C.shiftLo ep.1)).1 rc_t.1 with
      | none => rw [hrc] at hs; cases hs
      | some jp =>
        rw [hrc] at hs; dsimp only at hs
        by_cases hjp : jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1
        · rw [if_pos hjp] at hs
          have hva : (if ep.2 = true then C.src ep.1 else C.dst ep.1) = v_a :=
            congrArg Prod.fst (Option.some.inj hs)
          have hteth := (C.htethInc_iff v_f ep.1 ep.2).mpr ⟨tIdx, hinc⟩
          have hrev : ((C.isFrozen (C.src ep.1) != C.isFrozen (C.dst ep.1)) = true) ∧
              (if !ep.2 then C.dst ep.1 = v_a else C.src ep.1 = v_a) := by
            refine ⟨hteth.1, ?_⟩
            cases hb : ep.2 <;> simp [hb] at hva ⊢ <;> exact hva
          obtain ⟨rIdx, hrIdx⟩ := (C.htethInc_iff v_a ep.1 (!ep.2)).mp hrev
          refine ⟨rIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨sh', hs_orig⟩⟩, ?_⟩
          rw [hrIdx]; exact ⟨rfl, by cases ep.2 <;> rfl⟩
        · rw [if_neg hjp] at hs; cases hs
  refine le_trans (le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le) ?_
  have hbound : ∀ rIdx : Fin D_full, (S_by rIdx).card ≤ K_rc (sTeth D_full) := fun rIdx => by
    cases hr : C.tethInc v_a rIdx with
    | none =>
      have hemp : S_by rIdx = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ⟨v_f, sl_f, tIdx, rc_t⟩ ht => by
        simp only [S_by, Finset.mem_filter, hr] at ht
        cases hinc : C.tethInc v_f tIdx <;> simp [hinc] at ht
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    | some ep₂ =>
      let j₂ := depthOfSlot sl_a; let p₂ := prefixOfSlot sl_a
      refine le_trans (Finset.card_le_card_of_injOn (fun t => (t.2.1, t.2.2.2)) ?_ ?_)
        (card_applyRelCode_preimage_le ϱ (sTeth D_full) j₂ p₂ (αPerm (C.shiftLo ep₂.1)).1)
      · intro ⟨v_f, sl_f, tIdx, rc_t⟩ ht
        simp only [Finset.mem_coe, S_by, S, Finset.mem_filter, Finset.mem_univ, true_and, hr] at ht ⊢
        rcases ht.1 with ⟨sh', hs⟩
        have hsp := C.stepTeth1_spec αPerm hs
        dsimp only [stepTeth1] at hs
        by_cases hbad : C.isFrozen v_f = false ∨ (!decide (sl_f.1 < 2 * 2 ^ ϱ - 1)) = true
        · rw [if_pos hbad] at hs; cases hs
        rw [if_neg hbad] at hs
        cases hinc : C.tethInc v_f tIdx with
        | none => rw [hinc] at hs; cases hs
        | some ep₁ =>
          rw [hinc] at hs ht; dsimp only at hs ht
          have he12 : ep₁.1 = ep₂.1 := ht.2.1
          cases hrc : applyRelCode ϱ (sTeth D_full) (depthOfSlot sl_f.1) (prefixOfSlot sl_f.1)
              (αPerm (C.shiftLo ep₁.1)).1 rc_t.1 with
          | none => rw [hrc] at hs; cases hs
          | some jp =>
            rw [hrc] at hs; dsimp only at hs
            by_cases hjp : jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1
            · rw [if_pos hjp] at hs
              have hsl_eq : colSlot jp.1 jp.2 = sl_a := congrArg (fun p => p.2.1) (Option.some.inj hs)
              have hj_eq : jp.1 = j₂ := by dsimp only [j₂]; rw [← hsl_eq, depthOfSlot_colSlot hjp.2]
              have hp_eq : jp.2 = p₂ := by dsimp only [p₂]; rw [← hsl_eq, prefixOfSlot_colSlot hjp.2]
              refine ⟨hsp.2.1, ?_⟩
              rw [← he12, hrc]; exact congrArg some (Prod.ext hj_eq hp_eq)
            · rw [if_neg hjp] at hs; cases hs
      · intro ⟨v₁a, sl₁a, t₁, rc₁⟩ h₁ ⟨v₁b, sl₁b, t₂, rc₂⟩ h₂ hEq
        simp only [Finset.mem_coe, S_by, S, Finset.mem_filter, Finset.mem_univ, true_and, hr] at h₁ h₂
        have hsl : sl₁a = sl₁b := congrArg Prod.fst hEq
        have hrc : rc₁ = rc₂ := congrArg Prod.snd hEq
        cases hinc₁ : C.tethInc v₁a t₁ with
        | none => rw [hinc₁] at h₁; exact h₁.2.elim
        | some ep₁a =>
          cases hinc₂ : C.tethInc v₁b t₂ with
          | none => rw [hinc₂] at h₂; exact h₂.2.elim
          | some ep₁b =>
            rw [hinc₁] at h₁; rw [hinc₂] at h₂; dsimp only at h₁ h₂
            have heq_ep : ep₁a = ep₁b := Prod.ext (h₁.2.1.trans h₂.2.1.symm) (h₁.2.2.trans h₂.2.2.symm)
            have ht₁ := (C.htethInc_iff v₁a ep₁a.1 ep₁a.2).mpr ⟨t₁, hinc₁⟩
            have ht₂ := (C.htethInc_iff v₁b ep₁b.1 ep₁b.2).mpr ⟨t₂, hinc₂⟩
            have hv_eq : v₁a = v₁b := by
              rw [heq_ep] at ht₁
              cases hb : ep₁b.2 <;> simp [hb] at ht₁ ht₂ <;> exact ht₁.2.symm.trans ht₂.2
            subst hv_eq; rw [heq_ep] at hinc₁
            exact Prod.ext rfl (Prod.ext hsl (Prod.ext (C.htethInc_inj v₁a t₁ t₂ ep₁b hinc₁ hinc₂) hrc))
  calc ∑ rIdx : Fin D_full, (S_by rIdx).card
      ≤ ∑ _rIdx : Fin D_full, K_rc (sTeth D_full) := Finset.sum_le_sum fun rIdx _ => hbound rIdx
    _ = D_full * K_rc (sTeth D_full) := by simp

private abbrev ActKeyRaw (H ϱ Δ : ℕ) :=
  Fin H × Fin (2 * 2 ^ ϱ) × ActStepKey Δ × ActStepKey Δ × ActStepKey Δ

private abbrev TethKeyRaw (H ϱ Δ D_full : ℕ) :=
  Fin H × Fin (2 * 2 ^ ϱ) × Fin D_full × Fin (K_rc (sTeth D_full)) × ActStepKey Δ

private def isValidHostKey (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    (k : ActKeyRaw H ϱ Δ ⊕ TethKeyRaw H ϱ Δ D_full) : Bool :=
  match k with
  | Sum.inl ⟨v₀, sl₀, k1, k2, k3⟩ => (C.evalAct3 αPerm v₀ sl₀ k1 k2 k3).isSome
  | Sum.inr ⟨v_f, sl_f, tIdx, rc_t, kA⟩ => (C.evalTeth αPerm v_f sl_f tIdx rc_t kA).isSome

private abbrev ValidHostKey (αPerm : Equiv.Perm (Fin (2 ^ ϱ))) :=
  { k : ActKeyRaw H ϱ Δ ⊕ TethKeyRaw H ϱ Δ D_full // C.isValidHostKey αPerm k = true }

private noncomputable def E_out (αPerm : Equiv.Perm (Fin (2 ^ ϱ))) : ℕ :=
  Fintype.card (C.ValidHostKey αPerm)

private noncomputable def hostEdgeEquiv (αPerm : Equiv.Perm (Fin (2 ^ ϱ))) :
    Fin (C.E_out αPerm) ≃ C.ValidHostKey αPerm :=
  (Fintype.equivFin (C.ValidHostKey αPerm)).symm

private def keySrc (k : ActKeyRaw H ϱ Δ ⊕ TethKeyRaw H ϱ Δ D_full) : Fin (3 * 2 ^ ϱ * H) :=
  match k with
  | Sum.inl ⟨v₀, sl₀, _, _, _⟩ => mkHostPos (H := H) (ϱ := ϱ) v₀ sl₀.1
  | Sum.inr ⟨v_f, sl_f, _, _, _⟩ => mkHostPos (H := H) (ϱ := ϱ) v_f sl_f.1

private def keyDstShift (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    (k : ActKeyRaw H ϱ Δ ⊕ TethKeyRaw H ϱ Δ D_full) : Fin (3 * 2 ^ ϱ * H) × (Fin (μ - ϱ) → Bool) :=
  match k with
  | Sum.inl ⟨v₀, sl₀, k1, k2, k3⟩ =>
    match C.evalAct3 αPerm v₀ sl₀ k1 k2 k3 with
    | some (v₃, sl₃, sh) => (mkHostPos (H := H) (ϱ := ϱ) v₃ sl₃, sh)
    | none => (mkHostPos (H := H) (ϱ := ϱ) v₀ sl₀.1, fun _ => false)
  | Sum.inr ⟨v_f, sl_f, tIdx, rc_t, kA⟩ =>
    match C.evalTeth αPerm v_f sl_f tIdx rc_t kA with
    | some (v_a, sl_a, sh) => (mkHostPos (H := H) (ϱ := ϱ) v_a sl_a, sh)
    | none => (mkHostPos (H := H) (ϱ := ϱ) v_f sl_f.1, fun _ => false)

private noncomputable def src_out (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    (e' : Fin (C.E_out αPerm)) : Fin (3 * 2 ^ ϱ * H) :=
  keySrc (H := H) (ϱ := ϱ) (C.hostEdgeEquiv αPerm e').1

private noncomputable def dst_out (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    (e' : Fin (C.E_out αPerm)) : Fin (3 * 2 ^ ϱ * H) :=
  (C.keyDstShift αPerm (C.hostEdgeEquiv αPerm e').1).1

private noncomputable def shift_out (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    (e' : Fin (C.E_out αPerm)) : Fin (μ - ϱ) → Bool :=
  (C.keyDstShift αPerm (C.hostEdgeEquiv αPerm e').1).2

private lemma evalAct3_spec (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    {v₀ : Fin H} {sl₀ : Fin (2 * 2 ^ ϱ)} {k1 k2 k3 : ActStepKey Δ}
    {st3 : Fin H × ℕ × (Fin (μ - ϱ) → Bool)}
    (h : C.evalAct3 αPerm v₀ sl₀ k1 k2 k3 = some st3) :
    C.isFrozen v₀ = false ∧ sl₀.1 < 2 * 2 ^ ϱ - 1 ∧
    C.isFrozen st3.1 = false ∧ st3.2.1 < 2 * 2 ^ ϱ - 1 ∧
    ∃ (len : ℕ) (walk : Fin (len + 1) → Fin H),
      len ≤ 3 ∧ walk 0 = v₀ ∧ walk (Fin.last len) = st3.1 ∧
      ∀ j : Fin len, ∃ e : Fin E,
        (C.src e = walk j.castSucc ∧ C.dst e = walk j.succ) ∨
        (C.dst e = walk j.castSucc ∧ C.src e = walk j.succ) := by
  dsimp only [evalAct3] at h
  cases h1 : C.stepAct1 αPerm (v₀, sl₀.1, fun _ => false) k1.1 k1.2 with
  | none => rw [h1] at h; cases h
  | some st1 =>
    rw [h1] at h; dsimp only at h
    cases h2 : C.stepAct1 αPerm st1 k2.1 k2.2 with
    | none => rw [h2] at h; cases h
    | some st2 =>
      rw [h2] at h; dsimp only at h
      have hp1 := C.stepAct1_preserves_active αPerm h1
      have hp2 := C.stepAct1_preserves_active αPerm h2
      have hp3 := C.stepAct1_preserves_active αPerm h
      refine ⟨hp1.1, hp1.2.1, hp3.2.2.1, hp3.2.2.2.1, ?_⟩
      -- Helper: concatenate 0-or-1 step onto a walk of length ≤ d
      have hconcat : ∀ {u v w : Fin H} {d : ℕ},
          (∃ (len : ℕ) (walk : Fin (len + 1) → Fin H),
            len ≤ d ∧ walk 0 = u ∧ walk (Fin.last len) = v ∧
            ∀ j : Fin len, ∃ e : Fin E,
              (C.src e = walk j.castSucc ∧ C.dst e = walk j.succ) ∨
              (C.dst e = walk j.castSucc ∧ C.src e = walk j.succ)) →
          (w = v ∨ ∃ e : Fin E, (C.src e = v ∧ C.dst e = w) ∨ (C.dst e = v ∧ C.src e = w)) →
          ∃ (len : ℕ) (walk : Fin (len + 1) → Fin H),
            len ≤ d + 1 ∧ walk 0 = u ∧ walk (Fin.last len) = w ∧
            ∀ j : Fin len, ∃ e : Fin E,
              (C.src e = walk j.castSucc ∧ C.dst e = walk j.succ) ∨
              (C.dst e = walk j.castSucc ∧ C.src e = walk j.succ) := by
        intro u v w d ⟨len, walk, hlen, hw0, hwl, hstep⟩ hvw
        rcases hvw with rfl | ⟨e, he⟩
        · exact ⟨len, walk, by omega, hw0, hwl, hstep⟩
        · refine ⟨len + 1, Fin.snoc walk w, by omega, ?_, Fin.snoc_last _ _, fun j => ?_⟩
          · rw [show (0 : Fin (len + 1 + 1)) = (0 : Fin (len + 1)).castSucc from rfl, Fin.snoc_castSucc]; exact hw0
          · refine Fin.lastCases ?_ (fun j' => ?_) j
            · rw [show (Fin.last len).castSucc = (Fin.last len).castSucc from rfl, Fin.snoc_castSucc,
                  Fin.succ_last, Fin.snoc_last, hwl]
              exact ⟨e, he⟩
            · rw [show j'.castSucc.castSucc = j'.castSucc.castSucc from rfl, Fin.snoc_castSucc,
                  show j'.castSucc.succ = j'.succ.castSucc from rfl, Fin.snoc_castSucc]
              exact hstep j'
      have hw0 : ∃ (len : ℕ) (walk : Fin (len + 1) → Fin H),
          len ≤ 0 ∧ walk 0 = v₀ ∧ walk (Fin.last len) = v₀ ∧
          ∀ j : Fin len, ∃ e : Fin E,
            (C.src e = walk j.castSucc ∧ C.dst e = walk j.succ) ∨
            (C.dst e = walk j.castSucc ∧ C.src e = walk j.succ) :=
        ⟨0, fun _ => v₀, le_refl 0, rfl, rfl, fun j => Fin.elim0 j⟩
      exact hconcat (hconcat (hconcat hw0 hp1.2.2.2.2) hp2.2.2.2.2) hp3.2.2.2.2

private lemma evalTeth_spec (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    {v_f : Fin H} {sl_f : Fin (2 * 2 ^ ϱ)} {tIdx : Fin D_full} {rc_t : Fin (K_rc (sTeth D_full))}
    {kA : ActStepKey Δ} {st2 : Fin H × ℕ × (Fin (μ - ϱ) → Bool)}
    (h : C.evalTeth αPerm v_f sl_f tIdx rc_t kA = some st2) :
    C.isFrozen v_f = true ∧ sl_f.1 < 2 * 2 ^ ϱ - 1 ∧
    C.isFrozen st2.1 = false ∧ st2.2.1 < 2 * 2 ^ ϱ - 1 ∧
    ∃ (len : ℕ) (walk : Fin (len + 1) → Fin H),
      len ≤ 3 ∧ walk 0 = v_f ∧ walk (Fin.last len) = st2.1 ∧
      ∀ j : Fin len, ∃ e : Fin E,
        (C.src e = walk j.castSucc ∧ C.dst e = walk j.succ) ∨
        (C.dst e = walk j.castSucc ∧ C.src e = walk j.succ) := by
  dsimp only [evalTeth] at h
  cases h1 : C.stepTeth1 αPerm v_f sl_f.1 tIdx rc_t with
  | none => rw [h1] at h; cases h
  | some st1 =>
    rw [h1] at h
    have hp1 := C.stepTeth1_spec αPerm h1
    have hp2 := C.stepAct1_preserves_active αPerm h
    refine ⟨hp1.1, hp1.2.1, hp2.2.2.1, hp2.2.2.2.1, ?_⟩
    rcases hp1.2.2.2.2 with ⟨e1, he1⟩
    rcases hp2.2.2.2.2 with heq | ⟨e2, he2⟩
    · refine ⟨1, ![v_f, st2.1], by omega, rfl, rfl, fun j => ?_⟩
      fin_cases j; exact ⟨e1, heq ▸ he1⟩
    · refine ⟨2, ![v_f, st1.1, st2.1], by omega, rfl, rfl, fun j => ?_⟩
      fin_cases j
      · exact ⟨e1, he1⟩
      · exact ⟨e2, he2⟩

private lemma card_evalAct3_dst_le (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    (v₃ : Fin H) (sl₃ : ℕ) (hsl₃ : sl₃ < 2 * 2 ^ ϱ - 1) :
    (Finset.univ.filter fun k : ActKeyRaw H ϱ Δ =>
      ∃ sh, C.evalAct3 αPerm k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 = some (v₃, sl₃, sh)).card ≤
    ((Δ + 1) * K_rc (sAct Δ)) ^ 3 := by
  let M := (Δ + 1) * K_rc (sAct Δ)
  let Pre (v : Fin H) (sl : ℕ) :=
    Finset.univ.filter fun t : Fin H × Fin (2 * 2 ^ ϱ) × Option (Fin Δ) × Fin (K_rc (sAct Δ)) =>
      ∃ sh', C.stepAct1 αPerm (t.1, t.2.1.1, fun _ => false) t.2.2.1 t.2.2.2 = some (v, sl, sh')
  have hPre_le : ∀ v sl, sl < 2 * 2 ^ ϱ - 1 → (Pre v sl).card ≤ M :=
    fun v sl hsl => C.card_stepAct1_preimage_le αPerm v sl hsl
  -- Map each valid 3-step key to its 3 consecutive preimage tuples
  let S := Finset.univ.filter fun k : ActKeyRaw H ϱ Δ =>
    ∃ sh, C.evalAct3 αPerm k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 = some (v₃, sl₃, sh)
  let T3 := Pre v₃ sl₃
  let T_all := T3.biUnion fun t3 =>
    (Pre t3.1 t3.2.1.1).biUnion fun t2 =>
      (Pre t2.1 t2.2.1.1).image fun t1 =>
        (t1.1, t1.2.1, (t1.2.2.1, t1.2.2.2), (t2.2.2.1, t2.2.2.2), (t3.2.2.1, t3.2.2.2))
  have hsub : S ⊆ T_all := by
    intro ⟨v₀, sl₀, k1, k2, k3⟩ hk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rcases hk with ⟨sh3, hev⟩
    dsimp only [evalAct3] at hev
    cases h1 : C.stepAct1 αPerm (v₀, sl₀.1, fun _ => false) k1.1 k1.2 with
    | none => rw [h1] at hev; cases hev
    | some st1 =>
      rw [h1] at hev; dsimp only at hev
      cases h2 : C.stepAct1 αPerm st1 k2.1 k2.2 with
      | none => rw [h2] at hev; cases hev
      | some st2 =>
        rw [h2] at hev; dsimp only at hev
        have hp1 := C.stepAct1_preserves_active αPerm h1
        have hp2 := C.stepAct1_preserves_active αPerm h2
        have hsl1 : st1.2.1 < 2 * 2 ^ ϱ := Nat.lt_of_lt_of_le hp1.2.2.2.1 (Nat.sub_le _ 1)
        have hsl2 : st2.2.1 < 2 * 2 ^ ϱ := Nat.lt_of_lt_of_le hp2.2.2.2.1 (Nat.sub_le _ 1)
        have h2' := C.stepAct1_shift_independent αPerm st1.1 st1.2.1 st1.2.2 (fun _ => false) k2.1 k2.2 h2
        have h3' := C.stepAct1_shift_independent αPerm st2.1 st2.2.1 st2.2.2 (fun _ => false) k3.1 k3.2 hev
        simp only [T_all, Finset.mem_biUnion, Finset.mem_image]
        refine ⟨(st2.1, ⟨st2.2.1, hsl2⟩, k3.1, k3.2), ?_,
          (st1.1, ⟨st1.2.1, hsl1⟩, k2.1, k2.2), ?_,
          (v₀, sl₀, k1.1, k1.2), ?_, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, h3'⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, h2'⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨st1.2.2, h1⟩⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  have hT3 : T3.card ≤ M := hPre_le v₃ sl₃ hsl₃
  have h1 : ∀ t3 ∈ T3, ((Pre t3.1 t3.2.1.1).biUnion fun t2 =>
      (Pre t2.1 t2.2.1.1).image fun t1 =>
        (t1.1, t1.2.1, (t1.2.2.1, t1.2.2.2), (t2.2.2.1, t2.2.2.2), (t3.2.2.1, t3.2.2.2))).card ≤ M ^ 2 := by
    intro t3 ht3
    simp only [T3, Pre, Finset.mem_filter, Finset.mem_univ, true_and] at ht3
    rcases ht3 with ⟨sh3, hs3⟩
    have hp3 := C.stepAct1_preserves_active αPerm hs3
    refine le_trans Finset.card_biUnion_le ?_
    calc ∑ t2 ∈ Pre t3.1 t3.2.1.1, ((Pre t2.1 t2.2.1.1).image _).card
        ≤ ∑ t2 ∈ Pre t3.1 t3.2.1.1, M := Finset.sum_le_sum fun t2 ht2 => by
          simp only [Pre, Finset.mem_filter, Finset.mem_univ, true_and] at ht2
          rcases ht2 with ⟨sh2, hs2⟩
          have hp2 := C.stepAct1_preserves_active αPerm hs2
          exact le_trans Finset.card_image_le (hPre_le t2.1 t2.2.1.1 hp2.2.1)
      _ = (Pre t3.1 t3.2.1.1).card * M := by simp
      _ ≤ M * M := Nat.mul_le_mul_right M (hPre_le t3.1 t3.2.1.1 hp3.2.1)
      _ = M ^ 2 := by ring
  calc T_all.card
      ≤ ∑ t3 ∈ T3, ((Pre t3.1 t3.2.1.1).biUnion _).card := Finset.card_biUnion_le
    _ ≤ ∑ _t3 ∈ T3, M ^ 2 := Finset.sum_le_sum h1
    _ = T3.card * M ^ 2 := by simp
    _ ≤ M * M ^ 2 := Nat.mul_le_mul_right _ hT3
    _ = M ^ 3 := by ring

private lemma card_evalTeth_dst_le (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    (v_a : Fin H) (sl_a : ℕ) (hsl_a : sl_a < 2 * 2 ^ ϱ - 1) :
    (Finset.univ.filter fun k : TethKeyRaw H ϱ Δ D_full =>
      ∃ sh, C.evalTeth αPerm k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 = some (v_a, sl_a, sh)).card ≤
    D_full * K_rc (sTeth D_full) * (Δ + 1) * K_rc (sAct Δ) := by
  let PreA := Finset.univ.filter fun t : Fin H × Fin (2 * 2 ^ ϱ) × Option (Fin Δ) × Fin (K_rc (sAct Δ)) =>
    ∃ sh', C.stepAct1 αPerm (t.1, t.2.1.1, fun _ => false) t.2.2.1 t.2.2.2 = some (v_a, sl_a, sh')
  let PreT (v : Fin H) (sl : ℕ) :=
    Finset.univ.filter fun t : Fin H × Fin (2 * 2 ^ ϱ) × Fin D_full × Fin (K_rc (sTeth D_full)) =>
      ∃ sh', C.stepTeth1 αPerm t.1 t.2.1.1 t.2.2.1 t.2.2.2 = some (v, sl, sh')
  let S := Finset.univ.filter fun k : TethKeyRaw H ϱ Δ D_full =>
    ∃ sh, C.evalTeth αPerm k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 = some (v_a, sl_a, sh)
  let T_all := PreA.biUnion fun tA =>
    (PreT tA.1 tA.2.1.1).image fun tT =>
      (tT.1, tT.2.1, tT.2.2.1, tT.2.2.2, (tA.2.2.1, tA.2.2.2))
  have hsub : S ⊆ T_all := by
    intro ⟨v_f, sl_f, tIdx, rc_t, kA⟩ hk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rcases hk with ⟨sh2, hev⟩
    dsimp only [evalTeth] at hev
    cases h1 : C.stepTeth1 αPerm v_f sl_f.1 tIdx rc_t with
    | none => rw [h1] at hev; cases hev
    | some st1 =>
      rw [h1] at hev
      have hp1 := C.stepTeth1_spec αPerm h1
      have hsl1 : st1.2.1 < 2 * 2 ^ ϱ := by have := Nat.two_pow_pos ϱ; omega
      have h2' := C.stepAct1_shift_independent αPerm st1.1 st1.2.1 st1.2.2 (fun _ => false) kA.1 kA.2 hev
      simp only [T_all, Finset.mem_biUnion, Finset.mem_image]
      refine ⟨(st1.1, ⟨st1.2.1, hsl1⟩, kA.1, kA.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, h2'⟩⟩,
        (v_f, sl_f, tIdx, rc_t),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨st1.2.2, h1⟩⟩, rfl⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  calc T_all.card
      ≤ ∑ tA ∈ PreA, ((PreT tA.1 tA.2.1.1).image _).card := Finset.card_biUnion_le
    _ ≤ ∑ _tA ∈ PreA, D_full * K_rc (sTeth D_full) := Finset.sum_le_sum fun tA _ =>
        le_trans Finset.card_image_le (C.card_stepTeth1_preimage_le αPerm tA.1 tA.2.1.1)
    _ = PreA.card * (D_full * K_rc (sTeth D_full)) := by simp
    _ ≤ ((Δ + 1) * K_rc (sAct Δ)) * (D_full * K_rc (sTeth D_full)) :=
        Nat.mul_le_mul_right _ (C.card_stepAct1_preimage_le αPerm v_a sl_a hsl_a)
    _ = D_full * K_rc (sTeth D_full) * (Δ + 1) * K_rc (sAct Δ) := by ring

private lemma hostGraph_bounds (αPerm : Equiv.Perm (Fin (2 ^ ϱ))) :
    let isFrOut (v' : Fin (3 * 2 ^ ϱ * H)) : Bool := C.isFrozen (originPos (H := H) (ϱ := ϱ) v')
    let isActOut (e' : Fin (C.E_out αPerm)) : Bool :=
      !isFrOut (C.src_out αPerm e') && !isFrOut (C.dst_out αPerm e')
    let c_deg := 2 * (Δ + 1) ^ 3 * (K_rc (sAct Δ)) ^ 3
    let D_full_out := c_deg + D_full * K_rc (sTeth D_full) * (Δ + 1) * K_rc (sAct Δ)
    (∀ e', ¬(isFrOut (C.src_out αPerm e') = true ∧ isFrOut (C.dst_out αPerm e') = true)) ∧
    (∀ v', isFrOut v' = false →
      (Finset.univ.filter (fun e' => isActOut e' = true ∧ C.src_out αPerm e' = v')).card +
      (Finset.univ.filter (fun e' => isActOut e' = true ∧ C.dst_out αPerm e' = v')).card ≤ c_deg) ∧
    (∀ v',
      (Finset.univ.filter (fun e' => C.src_out αPerm e' = v')).card +
      (Finset.univ.filter (fun e' => C.dst_out αPerm e' = v')).card ≤ D_full_out) ∧
    (∀ e', ∃ (len : ℕ) (walk : Fin (len + 1) → Fin H),
      len ≤ 3 ∧ walk 0 = originPos (H := H) (ϱ := ϱ) (C.src_out αPerm e') ∧
      walk (Fin.last len) = originPos (H := H) (ϱ := ϱ) (C.dst_out αPerm e') ∧
      ∀ j : Fin len, ∃ e : Fin E,
        (C.src e = walk j.castSucc ∧ C.dst e = walk j.succ) ∨
        (C.dst e = walk j.castSucc ∧ C.src e = walk j.succ)) := by
  intro isFrOut isActOut c_deg D_full_out
  have hkey_spec : ∀ (e' : Fin (C.E_out αPerm)),
      match (C.hostEdgeEquiv αPerm e').1 with
      | Sum.inl k =>
          isFrOut (C.src_out αPerm e') = false ∧ isFrOut (C.dst_out αPerm e') = false ∧
          (∃ st3, C.evalAct3 αPerm k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 = some st3 ∧
            C.src_out αPerm e' = mkHostPos (H := H) (ϱ := ϱ) k.1 k.2.1.1 ∧
            C.dst_out αPerm e' = mkHostPos (H := H) (ϱ := ϱ) st3.1 st3.2.1 ∧
            k.2.1.1 < 2 * 2 ^ ϱ - 1 ∧ st3.2.1 < 2 * 2 ^ ϱ - 1)
      | Sum.inr k =>
          isFrOut (C.src_out αPerm e') = true ∧ isFrOut (C.dst_out αPerm e') = false ∧
          (∃ st2, C.evalTeth αPerm k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 = some st2 ∧
            C.src_out αPerm e' = mkHostPos (H := H) (ϱ := ϱ) k.1 k.2.1.1 ∧
            C.dst_out αPerm e' = mkHostPos (H := H) (ϱ := ϱ) st2.1 st2.2.1 ∧
            k.2.1.1 < 2 * 2 ^ ϱ - 1 ∧ st2.2.1 < 2 * 2 ^ ϱ - 1) := by
    intro e'
    have hv := (C.hostEdgeEquiv αPerm e').2
    cases hk : (C.hostEdgeEquiv αPerm e').1 with
    | inl k =>
      rcases k with ⟨v₀, sl₀, k1, k2, k3⟩
      simp only [isValidHostKey, hk, Option.isSome_iff_exists] at hv
      rcases hv with ⟨st3, hev⟩
      have hsp := C.evalAct3_spec αPerm hev
      dsimp only [src_out, dst_out, keySrc, keyDstShift, isFrOut]
      rw [hk]; dsimp only [keySrc, keyDstShift]; rw [hev]
      rw [originPos_mkHostPos, originPos_mkHostPos]
      exact ⟨hsp.1, hsp.2.2.1, st3, rfl, rfl, rfl, hsp.2.1, hsp.2.2.2.1⟩
    | inr k =>
      rcases k with ⟨v_f, sl_f, tIdx, rc_t, kA⟩
      simp only [isValidHostKey, hk, Option.isSome_iff_exists] at hv
      rcases hv with ⟨st2, hev⟩
      have hsp := C.evalTeth_spec αPerm hev
      dsimp only [src_out, dst_out, keySrc, keyDstShift, isFrOut]
      rw [hk]; dsimp only [keySrc, keyDstShift]; rw [hev]
      rw [originPos_mkHostPos, originPos_mkHostPos]
      exact ⟨hsp.1, hsp.2.2.1, st2, rfl, rfl, rfl, hsp.2.1, hsp.2.2.2.1⟩
  have hnoFF : ∀ e', ¬(isFrOut (C.src_out αPerm e') = true ∧ isFrOut (C.dst_out αPerm e') = true) := by
    intro e' ⟨hs, hd⟩
    have hsp := hkey_spec e'
    cases hk : (C.hostEdgeEquiv αPerm e').1 with
    | inl k => rw [hk] at hsp; rw [hsp.2.1] at hd; cases hd
    | inr k => rw [hk] at hsp; rw [hsp.2.1] at hd; cases hd
  -- Split `e'` count by `inl` (active) and `inr` (tether)
  have hActSrc_le : ∀ v', (Finset.univ.filter fun e' =>
      (C.hostEdgeEquiv αPerm e').1.isLeft ∧ C.src_out αPerm e' = v').card ≤
      ((Δ + 1) * K_rc (sAct Δ)) ^ 3 := by
    intro v'
    let S := Finset.univ.filter fun e' => (C.hostEdgeEquiv αPerm e').1.isLeft ∧ C.src_out αPerm e' = v'
    let g : Fin (C.E_out αPerm) → ActStepKey Δ × ActStepKey Δ × ActStepKey Δ := fun e' =>
      match (C.hostEdgeEquiv αPerm e').1 with
      | Sum.inl ⟨_, _, k1, k2, k3⟩ => (k1, k2, k3)
      | Sum.inr _ => ((none, ⟨0, by unfold K_rc; have := Nat.one_le_two_pow (n := sAct Δ + 1); omega⟩),
                      (none, ⟨0, by unfold K_rc; have := Nat.one_le_two_pow (n := sAct Δ + 1); omega⟩),
                      (none, ⟨0, by unfold K_rc; have := Nat.one_le_two_pow (n := sAct Δ + 1); omega⟩))
    have hinj : Set.InjOn g (S : Set _) := by
      intro e₁ h₁ e₂ h₂ hEq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hsp₁ := hkey_spec e₁; have hsp₂ := hkey_spec e₂
      cases hk₁ : (C.hostEdgeEquiv αPerm e₁).1 with
      | inr _ => rw [hk₁] at h₁; simp at h₁
      | inl k₁ =>
        cases hk₂ : (C.hostEdgeEquiv αPerm e₂).1 with
        | inr _ => rw [hk₂] at h₂; simp at h₂
        | inl k₂ =>
          rw [hk₁] at hsp₁; rw [hk₂] at hsp₂
          dsimp only [g] at hEq; rw [hk₁, hk₂] at hEq
          rcases hsp₁.2.2 with ⟨_, _, hsrc₁, _, hsl₁, _⟩
          rcases hsp₂.2.2 with ⟨_, _, hsrc₂, _, hsl₂, _⟩
          have hmk : mkHostPos (H := H) (ϱ := ϱ) k₁.1 k₁.2.1.1 = mkHostPos (H := H) (ϱ := ϱ) k₂.1 k₂.2.1.1 :=
            hsrc₁.symm.trans (h₁.2.trans (h₂.2.symm.trans hsrc₂))
          have hvs := mkHostPos_inj (H := H) (ϱ := ϱ) (by omega) (by omega) hmk
          apply (C.hostEdgeEquiv αPerm).injective; apply Subtype.ext
          rw [hk₁, hk₂]; congr 1
          rcases k₁ with ⟨v₁, sl₁, a1, a2, a3⟩; rcases k₂ with ⟨v₂, sl₂, b1, b2, b3⟩
          dsimp only at hvs hEq
          exact Prod.ext hvs.1 (Prod.ext (Fin.ext hvs.2) hEq)
    calc S.card
        ≤ Fintype.card (ActStepKey Δ × ActStepKey Δ × ActStepKey Δ) :=
          le_trans (Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj) (by simp)
      _ = ((Δ + 1) * K_rc (sAct Δ)) ^ 3 := by
          simp [ActStepKey, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]; ring
  have hActDst_le : ∀ v', (Finset.univ.filter fun e' =>
      (C.hostEdgeEquiv αPerm e').1.isLeft ∧ C.dst_out αPerm e' = v').card ≤
      ((Δ + 1) * K_rc (sAct Δ)) ^ 3 := by
    intro v'
    let S := Finset.univ.filter fun e' => (C.hostEdgeEquiv αPerm e').1.isLeft ∧ C.dst_out αPerm e' = v'
    by_cases hsl : v'.1 % (3 * 2 ^ ϱ) < 2 * 2 ^ ϱ - 1
    · let v₃ := originPos (H := H) (ϱ := ϱ) v'
      let sl₃ := v'.1 % (3 * 2 ^ ϱ)
      have hv'_eq : mkHostPos (H := H) (ϱ := ϱ) v₃ sl₃ = v' := by
        ext; dsimp only [mkHostPos, originPos, v₃, sl₃]
        have hr : 0 < 3 * 2 ^ ϱ := Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)
        have hlt : v'.1 % (3 * 2 ^ ϱ) < 3 * 2 ^ ϱ := Nat.mod_lt _ hr
        rw [Nat.min_eq_left (by omega), Nat.mul_comm (v'.1 / (3 * 2 ^ ϱ)), Nat.div_add_mod]
      refine le_trans ?_ (C.card_evalAct3_dst_le αPerm v₃ sl₃ hsl)
      let f : Fin (C.E_out αPerm) → ActKeyRaw H ϱ Δ := fun e' =>
        match (C.hostEdgeEquiv αPerm e').1 with
        | Sum.inl k => k
        | Sum.inr k => (k.1, k.2.1,
            (none, ⟨0, by unfold K_rc; have := Nat.one_le_two_pow (n := sAct Δ + 1); omega⟩),
            (none, ⟨0, by unfold K_rc; have := Nat.one_le_two_pow (n := sAct Δ + 1); omega⟩),
            (none, ⟨0, by unfold K_rc; have := Nat.one_le_two_pow (n := sAct Δ + 1); omega⟩))
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro e' he'
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
        have hsp := hkey_spec e'
        cases hk : (C.hostEdgeEquiv αPerm e').1 with
        | inr _ => rw [hk] at he'; simp at he'
        | inl k =>
          rw [hk] at hsp; dsimp only [f]; rw [hk]
          rcases hsp.2.2 with ⟨st3, hev, _, hdst, _, hsl3'⟩
          have hmk : mkHostPos (H := H) (ϱ := ϱ) st3.1 st3.2.1 = mkHostPos (H := H) (ϱ := ϱ) v₃ sl₃ :=
            hdst.symm.trans (he'.2.trans hv'_eq.symm)
          have hvs := mkHostPos_inj (H := H) (ϱ := ϱ) (by omega) (by omega) hmk
          exact ⟨st3.2.2, by rwa [← hvs.1, ← hvs.2]⟩
      · intro e₁ h₁ e₂ h₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        cases hk₁ : (C.hostEdgeEquiv αPerm e₁).1 with
        | inr _ => rw [hk₁] at h₁; simp at h₁
        | inl k₁ =>
          cases hk₂ : (C.hostEdgeEquiv αPerm e₂).1 with
          | inr _ => rw [hk₂] at h₂; simp at h₂
          | inl k₂ =>
            dsimp only [f] at hEq; rw [hk₁, hk₂] at hEq; dsimp only at hEq
            apply (C.hostEdgeEquiv αPerm).injective; apply Subtype.ext; rw [hk₁, hk₂, hEq]
    · have hemp : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e' he' => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he'
        have hsp := hkey_spec e'
        cases hk : (C.hostEdgeEquiv αPerm e').1 with
        | inr _ => rw [hk] at he'; simp at he'
        | inl k =>
          rw [hk] at hsp
          rcases hsp.2.2 with ⟨st3, _, _, hdst, _, hsl3'⟩
          have hmod : v'.1 % (3 * 2 ^ ϱ) = st3.2.1 := by
            rw [← he'.2, hdst]; dsimp only [mkHostPos]
            have hr : 0 < 3 * 2 ^ ϱ := Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)
            rw [Nat.min_eq_left (by omega), Nat.mul_comm st3.1.1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega
      change S.card ≤ _; rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  have hTethSrc_le : ∀ v', (Finset.univ.filter fun e' =>
      (C.hostEdgeEquiv αPerm e').1.isRight ∧ C.src_out αPerm e' = v').card ≤
      D_full * K_rc (sTeth D_full) * (Δ + 1) * K_rc (sAct Δ) := by
    intro v'
    let S := Finset.univ.filter fun e' => (C.hostEdgeEquiv αPerm e').1.isRight ∧ C.src_out αPerm e' = v'
    by_cases hD0 : D_full = 0
    · exfalso; have := C.hΔ; have := C.hΔD; omega
    let g : Fin (C.E_out αPerm) → Fin D_full × Fin (K_rc (sTeth D_full)) × ActStepKey Δ := fun e' =>
      match (C.hostEdgeEquiv αPerm e').1 with
      | Sum.inr ⟨_, _, tIdx, rc_t, kA⟩ => (tIdx, rc_t, kA)
      | Sum.inl _ => (⟨0, Nat.pos_of_ne_zero hD0⟩,
                      ⟨0, by unfold K_rc; have := Nat.one_le_two_pow (n := sTeth D_full + 1); omega⟩,
                      (none, ⟨0, by unfold K_rc; have := Nat.one_le_two_pow (n := sAct Δ + 1); omega⟩))
    have hinj : Set.InjOn g (S : Set _) := by
      intro e₁ h₁ e₂ h₂ hEq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hsp₁ := hkey_spec e₁; have hsp₂ := hkey_spec e₂
      cases hk₁ : (C.hostEdgeEquiv αPerm e₁).1 with
      | inl _ => rw [hk₁] at h₁; simp at h₁
      | inr k₁ =>
        cases hk₂ : (C.hostEdgeEquiv αPerm e₂).1 with
        | inl _ => rw [hk₂] at h₂; simp at h₂
        | inr k₂ =>
          rw [hk₁] at hsp₁; rw [hk₂] at hsp₂
          dsimp only [g] at hEq; rw [hk₁, hk₂] at hEq
          rcases hsp₁.2.2 with ⟨_, _, hsrc₁, _, hsl₁, _⟩
          rcases hsp₂.2.2 with ⟨_, _, hsrc₂, _, hsl₂, _⟩
          have hmk : mkHostPos (H := H) (ϱ := ϱ) k₁.1 k₁.2.1.1 = mkHostPos (H := H) (ϱ := ϱ) k₂.1 k₂.2.1.1 :=
            hsrc₁.symm.trans (h₁.2.trans (h₂.2.symm.trans hsrc₂))
          have hvs := mkHostPos_inj (H := H) (ϱ := ϱ) (by omega) (by omega) hmk
          apply (C.hostEdgeEquiv αPerm).injective; apply Subtype.ext
          rw [hk₁, hk₂]; congr 1
          rcases k₁ with ⟨v₁, sl₁, a1, a2, a3⟩; rcases k₂ with ⟨v₂, sl₂, b1, b2, b3⟩
          dsimp only at hvs hEq
          exact Prod.ext hvs.1 (Prod.ext (Fin.ext hvs.2) hEq)
    calc S.card
        ≤ Fintype.card (Fin D_full × Fin (K_rc (sTeth D_full)) × ActStepKey Δ) :=
          le_trans (Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj) (by simp)
      _ = D_full * K_rc (sTeth D_full) * (Δ + 1) * K_rc (sAct Δ) := by
          simp [ActStepKey, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]; ring
  have hTethDst_le : ∀ v', (Finset.univ.filter fun e' =>
      (C.hostEdgeEquiv αPerm e').1.isRight ∧ C.dst_out αPerm e' = v').card ≤
      D_full * K_rc (sTeth D_full) * (Δ + 1) * K_rc (sAct Δ) := by
    intro v'
    let S := Finset.univ.filter fun e' => (C.hostEdgeEquiv αPerm e').1.isRight ∧ C.dst_out αPerm e' = v'
    by_cases hsl : v'.1 % (3 * 2 ^ ϱ) < 2 * 2 ^ ϱ - 1
    · by_cases hD0 : D_full = 0
      · exfalso; have := C.hΔ; have := C.hΔD; omega
      let v_a := originPos (H := H) (ϱ := ϱ) v'
      let sl_a := v'.1 % (3 * 2 ^ ϱ)
      have hv'_eq : mkHostPos (H := H) (ϱ := ϱ) v_a sl_a = v' := by
        ext; dsimp only [mkHostPos, originPos, v_a, sl_a]
        have hr : 0 < 3 * 2 ^ ϱ := Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)
        have hlt : v'.1 % (3 * 2 ^ ϱ) < 3 * 2 ^ ϱ := Nat.mod_lt _ hr
        rw [Nat.min_eq_left (by omega), Nat.mul_comm (v'.1 / (3 * 2 ^ ϱ)), Nat.div_add_mod]
      refine le_trans ?_ (C.card_evalTeth_dst_le αPerm v_a sl_a hsl)
      let f : Fin (C.E_out αPerm) → TethKeyRaw H ϱ Δ D_full := fun e' =>
        match (C.hostEdgeEquiv αPerm e').1 with
        | Sum.inr k => k
        | Sum.inl k => (k.1, k.2.1, ⟨0, Nat.pos_of_ne_zero hD0⟩,
            ⟨0, by unfold K_rc; have := Nat.one_le_two_pow (n := sTeth D_full + 1); omega⟩, k.2.2.1)
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro e' he'
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
        have hsp := hkey_spec e'
        cases hk : (C.hostEdgeEquiv αPerm e').1 with
        | inl _ => rw [hk] at he'; simp at he'
        | inr k =>
          rw [hk] at hsp; dsimp only [f]; rw [hk]
          rcases hsp.2.2 with ⟨st2, hev, _, hdst, _, hsla'⟩
          have hmk : mkHostPos (H := H) (ϱ := ϱ) st2.1 st2.2.1 = mkHostPos (H := H) (ϱ := ϱ) v_a sl_a :=
            hdst.symm.trans (he'.2.trans hv'_eq.symm)
          have hvs := mkHostPos_inj (H := H) (ϱ := ϱ) (by omega) (by omega) hmk
          exact ⟨st2.2.2, by rwa [← hvs.1, ← hvs.2]⟩
      · intro e₁ h₁ e₂ h₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        cases hk₁ : (C.hostEdgeEquiv αPerm e₁).1 with
        | inl _ => rw [hk₁] at h₁; simp at h₁
        | inr k₁ =>
          cases hk₂ : (C.hostEdgeEquiv αPerm e₂).1 with
          | inl _ => rw [hk₂] at h₂; simp at h₂
          | inr k₂ =>
            dsimp only [f] at hEq; rw [hk₁, hk₂] at hEq; dsimp only at hEq
            apply (C.hostEdgeEquiv αPerm).injective; apply Subtype.ext; rw [hk₁, hk₂, hEq]
    · have hemp : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e' he' => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he'
        have hsp := hkey_spec e'
        cases hk : (C.hostEdgeEquiv αPerm e').1 with
        | inl _ => rw [hk] at he'; simp at he'
        | inr k =>
          rw [hk] at hsp
          rcases hsp.2.2 with ⟨st2, _, _, hdst, _, hsla'⟩
          have hmod : v'.1 % (3 * 2 ^ ϱ) = st2.2.1 := by
            rw [← he'.2, hdst]; dsimp only [mkHostPos]
            have hr : 0 < 3 * 2 ^ ϱ := Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)
            rw [Nat.min_eq_left (by omega), Nat.mul_comm st2.1.1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega
      change S.card ≤ _; rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  refine ⟨hnoFF, ?_, ?_, ?_⟩
  · intro v' _
    have hsub1 : Finset.univ.filter (fun e' => isActOut e' = true ∧ C.src_out αPerm e' = v') ⊆
        Finset.univ.filter (fun e' => (C.hostEdgeEquiv αPerm e').1.isLeft ∧ C.src_out αPerm e' = v') := by
      intro e' he'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
      refine ⟨?_, he'.2⟩
      have hsp := hkey_spec e'
      cases hk : (C.hostEdgeEquiv αPerm e').1 with
      | inl _ => rfl
      | inr _ => rw [hk] at hsp; dsimp only [isActOut] at he'; rw [hsp.1] at he'; simp at he'
    have hsub2 : Finset.univ.filter (fun e' => isActOut e' = true ∧ C.dst_out αPerm e' = v') ⊆
        Finset.univ.filter (fun e' => (C.hostEdgeEquiv αPerm e').1.isLeft ∧ C.dst_out αPerm e' = v') := by
      intro e' he'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
      refine ⟨?_, he'.2⟩
      have hsp := hkey_spec e'
      cases hk : (C.hostEdgeEquiv αPerm e').1 with
      | inl _ => rfl
      | inr _ => rw [hk] at hsp; dsimp only [isActOut] at he'; rw [hsp.1] at he'; simp at he'
    have h1 := le_trans (Finset.card_le_card hsub1) (hActSrc_le v')
    have h2 := le_trans (Finset.card_le_card hsub2) (hActDst_le v')
    have hcdeg : ((Δ + 1) * K_rc (sAct Δ)) ^ 3 + ((Δ + 1) * K_rc (sAct Δ)) ^ 3 = c_deg := by
      dsimp only [c_deg]; ring
    omega
  · intro v'
    by_cases hfr : isFrOut v' = true
    · have hsrc_sub : Finset.univ.filter (fun e' => C.src_out αPerm e' = v') ⊆
          Finset.univ.filter (fun e' => (C.hostEdgeEquiv αPerm e').1.isRight ∧ C.src_out αPerm e' = v') := by
        intro e' he'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
        refine ⟨?_, he'⟩
        have hsp := hkey_spec e'
        cases hk : (C.hostEdgeEquiv αPerm e').1 with
        | inr _ => rfl
        | inl _ => rw [hk] at hsp; rw [he', hfr] at hsp; cases hsp.1
      have hdst_empty : Finset.univ.filter (fun e' => C.dst_out αPerm e' = v') = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun e' he' => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
          have hsp := hkey_spec e'
          cases hk : (C.hostEdgeEquiv αPerm e').1 with
          | inl _ => rw [hk] at hsp; rw [he', hfr] at hsp; cases hsp.2.1
          | inr _ => rw [hk] at hsp; rw [he', hfr] at hsp; cases hsp.2.1
      rw [hdst_empty, Finset.card_empty, add_zero]
      exact le_trans (le_trans (Finset.card_le_card hsrc_sub) (hTethSrc_le v')) (by dsimp only [D_full_out]; omega)
    · have hfrf : isFrOut v' = false := Bool.eq_false_iff.mpr hfr
      have hsrc_sub : Finset.univ.filter (fun e' => C.src_out αPerm e' = v') ⊆
          Finset.univ.filter (fun e' => (C.hostEdgeEquiv αPerm e').1.isLeft ∧ C.src_out αPerm e' = v') := by
        intro e' he'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
        refine ⟨?_, he'⟩
        have hsp := hkey_spec e'
        cases hk : (C.hostEdgeEquiv αPerm e').1 with
        | inl _ => rfl
        | inr _ => rw [hk] at hsp; rw [he', hfrf] at hsp; cases hsp.1
      have hdst_split : (Finset.univ.filter (fun e' => C.dst_out αPerm e' = v')).card ≤
          (Finset.univ.filter fun e' => (C.hostEdgeEquiv αPerm e').1.isLeft ∧ C.dst_out αPerm e' = v').card +
          (Finset.univ.filter fun e' => (C.hostEdgeEquiv αPerm e').1.isRight ∧ C.dst_out αPerm e' = v').card := by
        rw [← Finset.card_union_of_disjoint]
        · apply Finset.card_le_card; intro e' he'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he' ⊢
          cases hk : (C.hostEdgeEquiv αPerm e').1 <;> simp [he']
        · rw [Finset.disjoint_left]; intro e' h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          cases hk : (C.hostEdgeEquiv αPerm e').1 <;> rw [hk] at h1 h2 <;> simp at h1 h2
      have h1 := le_trans (Finset.card_le_card hsrc_sub) (hActSrc_le v')
      have h2 := hActDst_le v'
      have h3 := hTethDst_le v'
      have hcdeg : ((Δ + 1) * K_rc (sAct Δ)) ^ 3 + ((Δ + 1) * K_rc (sAct Δ)) ^ 3 = c_deg := by
        dsimp only [c_deg]; ring
      dsimp only [D_full_out]; omega
  · intro e'
    have hsp := hkey_spec e'
    cases hk : (C.hostEdgeEquiv αPerm e').1 with
    | inl k =>
      rw [hk] at hsp
      rcases hsp.2.2 with ⟨st3, hev, hsrc, hdst, _, _⟩
      rw [hsrc, hdst, originPos_mkHostPos, originPos_mkHostPos]
      exact (C.evalAct3_spec αPerm hev).2.2.2.2
    | inr k =>
      rw [hk] at hsp
      rcases hsp.2.2 with ⟨st2, hev, hsrc, hdst, _, _⟩
      rw [hsrc, hdst, originPos_mkHostPos, originPos_mkHostPos]
      exact (C.evalTeth_spec αPerm hev).2.2.2.2

private lemma exists_actHostEdge (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    {v₀ : Fin H} {sl₀ : ℕ} {st1 st2 st3 : Fin H × ℕ × (Fin (μ - ϱ) → Bool)}
    {oa1 oa2 oa3 : Option (Fin Δ)} {rc1 rc2 rc3 : Fin (K_rc (sAct Δ))}
    (h1 : C.stepAct1 αPerm (v₀, sl₀, fun _ => false) oa1 rc1 = some st1)
    (h2 : C.stepAct1 αPerm st1 oa2 rc2 = some st2)
    (h3 : C.stepAct1 αPerm st2 oa3 rc3 = some st3) :
    ∃ e' : Fin (C.E_out αPerm),
      C.src_out αPerm e' = mkHostPos (H := H) (ϱ := ϱ) v₀ sl₀ ∧
      C.dst_out αPerm e' = mkHostPos (H := H) (ϱ := ϱ) st3.1 st3.2.1 ∧
      C.shift_out αPerm e' = st3.2.2 := by
  have hp1 := C.stepAct1_preserves_active αPerm h1
  have hsl₀ : sl₀ < 2 * 2 ^ ϱ := Nat.lt_of_lt_of_le hp1.2.1 (Nat.sub_le _ 1)
  let k : ActKeyRaw H ϱ Δ := (v₀, ⟨sl₀, hsl₀⟩, (oa1, rc1), (oa2, rc2), (oa3, rc3))
  have hev : C.evalAct3 αPerm v₀ ⟨sl₀, hsl₀⟩ (oa1, rc1) (oa2, rc2) (oa3, rc3) = some st3 := by
    dsimp only [evalAct3]; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
  have hval : C.isValidHostKey αPerm (Sum.inl k) = true := by
    simp [isValidHostKey, k, hev]
  let e' : Fin (C.E_out αPerm) := (C.hostEdgeEquiv αPerm).symm ⟨Sum.inl k, hval⟩
  refine ⟨e', ?_, ?_, ?_⟩
  · dsimp only [src_out, e']; rw [Equiv.apply_symm_apply]; rfl
  · dsimp only [dst_out, e']; rw [Equiv.apply_symm_apply]; dsimp only [keyDstShift, k]; rw [hev]
  · dsimp only [shift_out, e']; rw [Equiv.apply_symm_apply]; dsimp only [keyDstShift, k]; rw [hev]

private lemma exists_tethHostEdge (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    {v_f : Fin H} {sl_f : ℕ} {st1 st2 : Fin H × ℕ × (Fin (μ - ϱ) → Bool)}
    {tIdx : Fin D_full} {rc_t : Fin (K_rc (sTeth D_full))}
    {oa : Option (Fin Δ)} {rc_a : Fin (K_rc (sAct Δ))}
    (h1 : C.stepTeth1 αPerm v_f sl_f tIdx rc_t = some st1)
    (h2 : C.stepAct1 αPerm st1 oa rc_a = some st2) :
    ∃ e' : Fin (C.E_out αPerm),
      C.src_out αPerm e' = mkHostPos (H := H) (ϱ := ϱ) v_f sl_f ∧
      C.dst_out αPerm e' = mkHostPos (H := H) (ϱ := ϱ) st2.1 st2.2.1 ∧
      C.shift_out αPerm e' = st2.2.2 := by
  have hp1 := C.stepTeth1_spec αPerm h1
  have hsl_f : sl_f < 2 * 2 ^ ϱ := Nat.lt_of_lt_of_le hp1.2.1 (Nat.sub_le _ 1)
  let k : TethKeyRaw H ϱ Δ D_full := (v_f, ⟨sl_f, hsl_f⟩, tIdx, rc_t, (oa, rc_a))
  have hev : C.evalTeth αPerm v_f ⟨sl_f, hsl_f⟩ tIdx rc_t (oa, rc_a) = some st2 := by
    dsimp only [evalTeth]; rw [h1]; dsimp only; rw [h2]
  have hval : C.isValidHostKey αPerm (Sum.inr k) = true := by
    simp [isValidHostKey, k, hev]
  let e' : Fin (C.E_out αPerm) := (C.hostEdgeEquiv αPerm).symm ⟨Sum.inr k, hval⟩
  refine ⟨e', ?_, ?_, ?_⟩
  · dsimp only [src_out, e']; rw [Equiv.apply_symm_apply]; rfl
  · dsimp only [dst_out, e']; rw [Equiv.apply_symm_apply]; dsimp only [keyDstShift, k]; rw [hev]
  · dsimp only [shift_out, e']; rw [Equiv.apply_symm_apply]; dsimp only [keyDstShift, k]; rw [hev]

end SubCtx

/-! ## Section 5: `SubData` Context & Full Expectation Bound -/

private lemma bitParity_xor (n a b : ℕ) :
    bitParity n (a ^^^ b) = xor (bitParity n a) (bitParity n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change xor (bitParity n (a ^^^ b)) (Nat.testBit (a ^^^ b) n) =
      xor (xor (bitParity n a) (Nat.testBit a n)) (xor (bitParity n b) (Nat.testBit b n))
    rw [ih, Nat.testBit_xor]
    cases bitParity n a <;> cases bitParity n b <;> cases Nat.testBit a n <;> cases Nat.testBit b n <;> rfl

private lemma land_xor_distrib (φ a b : ℕ) : φ &&& (a ^^^ b) = (φ &&& a) ^^^ (φ &&& b) := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases Nat.testBit φ k <;> cases Nat.testBit a k <;> cases Nat.testBit b k <;> rfl

private lemma affineColor_xor (ϱ φ : ℕ) (b₀ : Bool) (i s : ℕ) :
    affineColor ϱ φ b₀ (i ^^^ s) = xor (affineColor ϱ φ b₀ i) (bitParity ϱ (φ &&& s)) := by
  unfold affineColor
  rw [land_xor_distrib, bitParity_xor]
  cases bitParity ϱ (φ &&& i) <;> cases bitParity ϱ (φ &&& s) <;> cases b₀ <;> rfl

private lemma xorVec_self_right {n : ℕ} (x y : Fin n → Bool) :
    xorVec (xorVec x y) y = x := by
  funext i; simp only [xorVec]; cases x i <;> cases y i <;> rfl

private def K1Of (Δ : ℕ) : ℕ := Δ * K_rc (sAct Δ)
private def AOf (Δ : ℕ) : ℕ := 2 ^ Nat.clog 2 (1024 * (1 + K1Of Δ))
private def cSubOf (Δ : ℕ) : ℕ := 2 * K1Of Δ + 1

private lemma AOf_ge (Δ : ℕ) : 1024 * (1 + K1Of Δ) ≤ AOf Δ :=
  Nat.le_pow_clog (by omega) _

private lemma AOf_pos (Δ : ℕ) : 1 ≤ AOf Δ := by
  have := AOf_ge Δ; omega

private structure SubData (H E μ ϱ Δ D_full B u S_scale b_gad numGad A_param : ℕ) (lam : ℝ) where
  C : SubCtx H E μ ϱ Δ D_full
  hA_ge : 1024 * (1 + K1Of Δ) ≤ A_param
  hb_gad : 1 ≤ b_gad
  hlam_pos : 0 < lam
  hlam_lt : lam < 2
  hnumGad : 1 ≤ numGad
  bundles : Fin numGad → Fin 8 → ℕ
  hbundles_sum : ∀ γ : Fin numGad, (∑ e : Fin 8, (bundles γ e : ℝ)) ≤ 2 * lam * (b_gad : ℝ)
  hu_pos : 1 ≤ u
  huB : u ≤ B
  hb_dvd : 2 * b_gad ∣ u
  hS : 1 ≤ S_scale
  hr_ge : cSubOf Δ ≤ 2 ^ ϱ
  width : Fin E → (Fin μ → Bool) → ℕ
  loadNat : Fin H → (Fin μ → Bool) → ℕ
  hact_dvd : ∀ e x, C.isActEdge e = true → u ∣ width e x
  hload_le : ∀ v x, loadNat v x ≤ S_scale * B
  hload_ge : ∀ v x, C.isFrozen v = false →
    S_scale * ((∑ e ∈ Finset.univ.filter (fun e => C.src e = v), width e x) +
               (∑ e ∈ Finset.univ.filter (fun e => C.dst e = v), width e (xorVec x (C.shift e)))) ≤
      loadNat v x
  αPerm : Fin (2 ^ ϱ - 1) → Equiv.Perm (Fin (2 ^ ϱ))
  colDepth : Fin (2 ^ ϱ - 1) → Fin H → Fin (2 ^ (μ - ϱ)) → Fin (2 ^ ϱ) → ℕ
  hα_lin : ∀ α (i₁ i₂ : Fin (2 ^ ϱ)),
    (αPerm α ⟨i₁.1 ^^^ i₂.1, Nat.xor_lt_two_pow i₁.2 i₂.2⟩).1 =
      (αPerm α i₁).1 ^^^ (αPerm α i₂).1
  hcolLoad : ∀ α v g i,
    let j := colDepth α v g i
    j ≤ ϱ ∧
    (∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
        (αPerm α i').1 >>> (ϱ - j) = (αPerm α i).1 >>> (ϱ - j)),
      loadNat v (C.xOf g i')) ≤ A_param * S_scale * B
  hcolStep : ∀ α e g i,
    let g' : Fin (2 ^ (μ - ϱ)) := ⟨g.1 ^^^ (C.shiftHi e).1, Nat.xor_lt_two_pow g.2 (C.shiftHi e).2⟩
    let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (C.shiftLo e).2⟩
    let j₁ := colDepth α (C.src e) g i
    let j₂ := colDepth α (C.dst e) g' i'
    j₁ ≤ j₂ + edgeStep Δ D_full (C.isTether e) ∧
    j₂ ≤ j₁ + edgeStep Δ D_full (C.isTether e)

namespace SubData

variable {H E μ ϱ Δ D_full B u S_scale b_gad numGad A_param : ℕ} {lam : ℝ}
variable (D : SubData H E μ ϱ Δ D_full B u S_scale b_gad numGad A_param lam)

private abbrev SubParam (ϱ : ℕ) := Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool

private def zUnit : ℕ := D.C.hϱ.trans (le_refl _) |> fun _ => u / (2 * b_gad)

private lemma zUnit_eq : D.zUnit = u / (2 * b_gad) := rfl

private lemma zUnit_pos : 1 ≤ D.zUnit :=
  Nat.div_pos (Nat.le_of_dvd D.hu_pos D.hb_dvd) (by have := D.hb_gad; omega)

private lemma two_mul_bgad_zUnit : 2 * (b_gad * D.zUnit) = u := by
  rw [zUnit_eq]
  have h := Nat.mul_div_cancel' D.hb_dvd
  linarith

private lemma bgad_zUnit_pos : 0 < b_gad * D.zUnit :=
  Nat.mul_pos (by have := D.hb_gad; omega) D.zUnit_pos

private def outWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e => D.C.src e = v), D.width e x

private def inWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e => D.C.dst e = v), D.width e (xorVec x (D.C.shift e))

private def isZeroAct (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : Bool :=
  !D.C.isFrozen v && decide (D.outWidth v (D.C.xOf g i) + D.inWidth v (D.C.xOf g i) = 0)

private def colSlotOf (α : Fin (2 ^ ϱ - 1)) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : ℕ :=
  let j := D.colDepth α v g i
  colSlot j ((D.αPerm α i).1 >>> (ϱ - j))

private lemma colSlotOf_lt (α : Fin (2 ^ ϱ - 1)) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) :
    D.colSlotOf α v g i < 2 * 2 ^ ϱ - 1 := by
  dsimp only [colSlotOf]
  have hj := (D.hcolLoad α v g i).1
  have hp : (D.αPerm α i).1 >>> (ϱ - D.colDepth α v g i) < 2 ^ D.colDepth α v g i := by
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    have hpow : 2 ^ (ϱ - D.colDepth α v g i) * 2 ^ D.colDepth α v g i = 2 ^ ϱ := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; exact (D.αPerm α i).2
  exact colSlot_lt hj hp

private lemma colSlotOf_lt_two_mul (α : Fin (2 ^ ϱ - 1)) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) :
    D.colSlotOf α v g i < 2 * 2 ^ ϱ :=
  Nat.lt_of_lt_of_le (D.colSlotOf_lt α v g i) (Nat.sub_le _ 1)

private lemma depthOfSlot_colSlotOf (α : Fin (2 ^ ϱ - 1)) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) :
    depthOfSlot (D.colSlotOf α v g i) = D.colDepth α v g i := by
  dsimp only [colSlotOf]
  have hj := (D.hcolLoad α v g i).1
  apply depthOfSlot_colSlot
  rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
  have hpow : 2 ^ (ϱ - D.colDepth α v g i) * 2 ^ D.colDepth α v g i = 2 ^ ϱ := by rw [← pow_add]; congr 1; omega
  rw [hpow]; exact (D.αPerm α i).2

private lemma prefixOfSlot_colSlotOf (α : Fin (2 ^ ϱ - 1)) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) :
    prefixOfSlot (D.colSlotOf α v g i) = (D.αPerm α i).1 >>> (ϱ - D.colDepth α v g i) := by
  dsimp only [colSlotOf]
  have hj := (D.hcolLoad α v g i).1
  apply prefixOfSlot_colSlot
  rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
  have hpow : 2 ^ (ϱ - D.colDepth α v g i) * 2 ^ D.colDepth α v g i = 2 ^ ϱ := by rw [← pow_add]; congr 1; omega
  rw [hpow]; exact (D.αPerm α i).2

private lemma colSlot_sum_loadNat_le (α : Fin (2 ^ ϱ - 1)) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl : ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf α v g i = sl),
      D.loadNat v (D.C.xOf g i)) ≤ A_param * S_scale * B := by
  set S := Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf α v g i = sl)
  by_cases hemp : S.Nonempty
  · rcases hemp with ⟨i₀, hi₀⟩
    have hi₀_eq : D.colSlotOf α v g i₀ = sl := (Finset.mem_filter.mp hi₀).2
    have hsub : S ⊆ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
        (D.αPerm α i').1 >>> (ϱ - D.colDepth α v g i₀) =
        (D.αPerm α i₀).1 >>> (ϱ - D.colDepth α v g i₀)) := by
      intro i' hi'
      have heq : D.colSlotOf α v g i' = D.colSlotOf α v g i₀ :=
        (Finset.mem_filter.mp hi').2.trans hi₀_eq.symm
      have hd : D.colDepth α v g i' = D.colDepth α v g i₀ := by
        rw [← D.depthOfSlot_colSlotOf α v g i', ← D.depthOfSlot_colSlotOf α v g i₀, heq]
      have hp : (D.αPerm α i').1 >>> (ϱ - D.colDepth α v g i') =
          (D.αPerm α i₀).1 >>> (ϱ - D.colDepth α v g i₀) := by
        rw [← D.prefixOfSlot_colSlotOf α v g i', ← D.prefixOfSlot_colSlotOf α v g i₀, heq]
      rw [hd] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _)
      (D.hcolLoad α v g i₀).2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty]; exact Nat.zero_le _

private def edgeWidthAt (e : Fin E) (isDst : Bool) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : ℕ :=
  if isDst then D.width e (xorVec (D.C.xOf g i) (D.C.shift e)) else D.width e (D.C.xOf g i)

private def actWidthAt (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : ℕ :=
  ∑ aIdx : Fin Δ, match D.C.actInc v aIdx with
  | none => 0
  | some (e, isDst) => D.edgeWidthAt e isDst g i

private def tethWidthAt (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : ℕ :=
  ∑ tIdx : Fin D_full, match D.C.tethInc v tIdx with
  | none => 0
  | some (e, isDst) => D.edgeWidthAt e isDst g i

private lemma actWidthAt_add_tethWidthAt {v : Fin H} (hfr : D.C.isFrozen v = false)
    (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) :
    D.actWidthAt v g i + D.tethWidthAt v g i = D.outWidth v (D.C.xOf g i) + D.inWidth v (D.C.xOf g i) := by
  -- Express `outWidth + inWidth` as sum over `Fin E × Bool` matching `src/dst`
  let f (ep : Fin E × Bool) : ℕ :=
    if (if ep.2 then D.C.dst ep.1 = v else D.C.src ep.1 = v) then D.edgeWidthAt ep.1 ep.2 g i else 0
  have hOI : D.outWidth v (D.C.xOf g i) + D.inWidth v (D.C.xOf g i) =
      ∑ ep : Fin E × Bool, f ep := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fintype.sum_bool, f, edgeWidthAt, outWidth, inWidth, Finset.sum_filter]
    rw [add_comm]; simp
  have hAct : D.actWidthAt v g i =
      ∑ ep ∈ Finset.univ.filter (fun ep : Fin E × Bool => D.C.isActEdge ep.1 = true), f ep := by
    let S := Finset.univ.filter (fun aIdx : Fin Δ => (D.C.actInc v aIdx).isSome)
    let T := Finset.univ.filter (fun ep : Fin E × Bool =>
      D.C.isActEdge ep.1 = true ∧ (if ep.2 then D.C.dst ep.1 = v else D.C.src ep.1 = v))
    have h1 : D.actWidthAt v g i = ∑ aIdx ∈ S, match D.C.actInc v aIdx with
        | none => 0 | some (e, isDst) => D.edgeWidthAt e isDst g i := by
      dsimp only [actWidthAt, S]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun aIdx : Fin Δ => (D.C.actInc v aIdx).isSome = true)]
      have hz : (∑ aIdx ∈ Finset.univ.filter (fun aIdx : Fin Δ => ¬(D.C.actInc v aIdx).isSome = true),
          match D.C.actInc v aIdx with | none => 0 | some (e, isDst) => D.edgeWidthAt e isDst g i) = 0 :=
        Finset.sum_eq_zero fun aIdx ha => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          cases h : D.C.actInc v aIdx <;> simp [h] at ha ⊢
      rw [hz, add_zero]
    have h2 : (∑ ep ∈ Finset.univ.filter (fun ep : Fin E × Bool => D.C.isActEdge ep.1 = true), f ep) =
        ∑ ep ∈ T, D.edgeWidthAt ep.1 ep.2 g i := by
      rw [Finset.sum_filter]; dsimp only [f, T]
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ep _ => ?_
      by_cases hA : D.C.isActEdge ep.1 = true <;> by_cases hE : (if ep.2 then D.C.dst ep.1 = v else D.C.src ep.1 = v) <;>
        simp [hA, hE]
    rw [h1, h2]
    refine Finset.sum_bij (fun aIdx ha => (D.C.actInc v aIdx).get (Finset.mem_filter.mp ha).2) ?_ ?_ ?_ ?_
    · intro aIdx ha
      have hs : (D.C.actInc v aIdx).isSome = true := (Finset.mem_filter.mp ha).2
      have heq : D.C.actInc v aIdx = some ((D.C.actInc v aIdx).get hs) := (Option.some_get hs).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.C.hactInc_iff v hfr _ _).mpr ⟨aIdx, heq⟩⟩
    · intro a₁ h₁ a₂ h₂ hEq
      have hs₁ := (Finset.mem_filter.mp h₁).2; have hs₂ := (Finset.mem_filter.mp h₂).2
      exact D.C.hactInc_inj v a₁ a₂ _ ((Option.some_get hs₁).symm.trans (congrArg some hEq)) (Option.some_get hs₂).symm
    · intro ep hep
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hep
      obtain ⟨aIdx, haIdx⟩ := (D.C.hactInc_iff v hfr ep.1 ep.2).mp hep
      refine ⟨aIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [haIdx]⟩, by simp [haIdx]⟩
    · intro aIdx ha
      have hs := (Finset.mem_filter.mp ha).2
      have hopt := Option.some_get hs
      generalize hval : (D.C.actInc v aIdx).get hs = p at hopt ⊢
      rw [← hopt]
  have hTeth : D.tethWidthAt v g i =
      ∑ ep ∈ Finset.univ.filter (fun ep : Fin E × Bool => D.C.isTether ep.1 = true), f ep := by
    let S := Finset.univ.filter (fun tIdx : Fin D_full => (D.C.tethInc v tIdx).isSome)
    let T := Finset.univ.filter (fun ep : Fin E × Bool =>
      D.C.isTether ep.1 = true ∧ (if ep.2 then D.C.dst ep.1 = v else D.C.src ep.1 = v))
    have h1 : D.tethWidthAt v g i = ∑ tIdx ∈ S, match D.C.tethInc v tIdx with
        | none => 0 | some (e, isDst) => D.edgeWidthAt e isDst g i := by
      dsimp only [tethWidthAt, S]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun tIdx : Fin D_full => (D.C.tethInc v tIdx).isSome = true)]
      have hz : (∑ tIdx ∈ Finset.univ.filter (fun tIdx : Fin D_full => ¬(D.C.tethInc v tIdx).isSome = true),
          match D.C.tethInc v tIdx with | none => 0 | some (e, isDst) => D.edgeWidthAt e isDst g i) = 0 :=
        Finset.sum_eq_zero fun tIdx ht => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          cases h : D.C.tethInc v tIdx <;> simp [h] at ht ⊢
      rw [hz, add_zero]
    have h2 : (∑ ep ∈ Finset.univ.filter (fun ep : Fin E × Bool => D.C.isTether ep.1 = true), f ep) =
        ∑ ep ∈ T, D.edgeWidthAt ep.1 ep.2 g i := by
      rw [Finset.sum_filter]; dsimp only [f, T]
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ep _ => ?_
      by_cases hA : D.C.isTether ep.1 = true <;> by_cases hE : (if ep.2 then D.C.dst ep.1 = v else D.C.src ep.1 = v) <;>
        simp [hA, hE]
    rw [h1, h2]
    refine Finset.sum_bij (fun tIdx ht => (D.C.tethInc v tIdx).get (Finset.mem_filter.mp ht).2) ?_ ?_ ?_ ?_
    · intro tIdx ht
      have hs := (Finset.mem_filter.mp ht).2
      have heq : D.C.tethInc v tIdx = some ((D.C.tethInc v tIdx).get hs) := (Option.some_get hs).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.C.htethInc_iff v _ _).mpr ⟨tIdx, heq⟩⟩
    · intro t₁ h₁ t₂ h₂ hEq
      have hs₁ := (Finset.mem_filter.mp h₁).2; have hs₂ := (Finset.mem_filter.mp h₂).2
      exact D.C.htethInc_inj v t₁ t₂ _ ((Option.some_get hs₁).symm.trans (congrArg some hEq)) (Option.some_get hs₂).symm
    · intro ep hep
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hep
      obtain ⟨tIdx, htIdx⟩ := (D.C.htethInc_iff v ep.1 ep.2).mp hep
      refine ⟨tIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [htIdx]⟩, by simp [htIdx]⟩
    · intro tIdx ht
      have hs := (Finset.mem_filter.mp ht).2
      have hopt := Option.some_get hs
      generalize hval : (D.C.tethInc v tIdx).get hs = p at hopt ⊢
      rw [← hopt]
  rw [hAct, hTeth, hOI]
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ⟨e, b⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hno := D.C.hnoFF e
    dsimp only [SubCtx.isActEdge, SubCtx.isTether]
    cases hs : D.C.isFrozen (D.C.src e) <;> cases hd : D.C.isFrozen (D.C.dst e) <;> simp_all
  · rw [Finset.disjoint_left]; intro ⟨e, b⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    dsimp only [SubCtx.isActEdge, SubCtx.isTether] at h1 h2
    cases hs : D.C.isFrozen (D.C.src e) <;> cases hd : D.C.isFrozen (D.C.dst e) <;> simp_all

private lemma u_dvd_actWidthAt {v : Fin H} (hfr : D.C.isFrozen v = false)
    (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) :
    u ∣ D.actWidthAt v g i := by
  dsimp only [actWidthAt]
  refine Finset.dvd_sum fun aIdx _ => ?_
  cases hinc : D.C.actInc v aIdx with
  | none => exact dvd_zero u
  | some ep =>
    have hact := (D.C.hactInc_iff v hfr ep.1 ep.2).mpr ⟨aIdx, hinc⟩
    dsimp only [edgeWidthAt]
    cases ep.2 <;> exact D.hact_dvd ep.1 _ hact.1

private lemma actWidthAt_le_B {v : Fin H} (hfr : D.C.isFrozen v = false)
    (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) :
    D.actWidthAt v g i ≤ B := by
  have h1 := D.hload_ge v (D.C.xOf g i) hfr
  have h2 := D.hload_le v (D.C.xOf g i)
  have h3 := D.actWidthAt_add_tethWidthAt hfr g i
  have h4 : S_scale * D.actWidthAt v g i ≤ S_scale * B := by
    have : D.actWidthAt v g i ≤ D.outWidth v (D.C.xOf g i) + D.inWidth v (D.C.xOf g i) := by omega
    exact le_trans (Nat.mul_le_mul_left S_scale this) (le_trans h1 h2)
  exact Nat.le_of_mul_le_mul_left h4 D.hS

private def thinPref (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : ℕ :=
  let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
  ∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
      D.isZeroAct v g i' = false ∧
      affineColor ϱ φ b₀ i'.1 = false ∧
      D.colSlotOf α v g i' = D.colSlotOf α v g i ∧
      (D.αPerm α i').1 < (D.αPerm α i).1),
    D.loadNat v (D.C.xOf g i')

private def packIdx (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : ℕ :=
  D.thinPref sub v g i / (S_scale * B)

private def packDem (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl m : ℕ) : ℕ :=
  let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
  ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
      D.isZeroAct v g i = false ∧
      affineColor ϱ φ b₀ i.1 = false ∧
      D.colSlotOf α v g i = sl ∧
      D.packIdx sub v g i = m),
    D.loadNat v (D.C.xOf g i)

private def packHalfCount (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl m : ℕ) : ℕ :=
  let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
  ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
      D.isZeroAct v g i = false ∧
      affineColor ϱ φ b₀ i.1 = false ∧
      D.colSlotOf α v g i = sl ∧
      D.packIdx sub v g i = m),
    (D.actWidthAt v g i / u)

private lemma packIdx_lt_A_of_act (sub : SubParam ϱ) {v : Fin H} (hfr : D.C.isFrozen v = false)
    (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) (hnz : D.isZeroAct v g i = false) :
    D.packIdx sub v g i < A_param := by
  have hload_pos : 0 < D.loadNat v (D.C.xOf g i) := by
    have hge := D.hload_ge v (D.C.xOf g i) hfr
    have hnz' : D.outWidth v (D.C.xOf g i) + D.inWidth v (D.C.xOf g i) ≠ 0 := by
      dsimp only [isZeroAct] at hnz; rw [hfr] at hnz; simpa using hnz
    have hS := D.hS
    have hpos : 0 < D.outWidth v (D.C.xOf g i) + D.inWidth v (D.C.xOf g i) := Nat.pos_of_ne_zero hnz'
    exact lt_of_lt_of_le (Nat.mul_pos hS hpos) hge
  have hSB : 0 < S_scale * B := Nat.mul_pos D.hS (lt_of_lt_of_le D.hu_pos D.huB)
  dsimp only [packIdx]
  apply Nat.div_lt_of_lt_mul
  set P := Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
    D.isZeroAct v g i' = false ∧ affineColor ϱ (bitsToNat sub.2.1) sub.2.2 i'.1 = false ∧
    D.colSlotOf sub.1 v g i' = D.colSlotOf sub.1 v g i ∧ (D.αPerm sub.1 i').1 < (D.αPerm sub.1 i).1)
  have hnotmem : i ∉ P := by simp [P]
  have hsub : insert i P ⊆ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
      D.colSlotOf sub.1 v g i' = D.colSlotOf sub.1 v g i) := by
    intro i' hi'
    rcases Finset.mem_insert.mp hi' with rfl | hP
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP).2.2.2.1⟩
  have hsum_le : D.loadNat v (D.C.xOf g i) + D.thinPref sub v g i ≤ A_param * (S_scale * B) := by
    have h1 : D.loadNat v (D.C.xOf g i) + D.thinPref sub v g i =
        ∑ i' ∈ insert i P, D.loadNat v (D.C.xOf g i') := by
      dsimp only [thinPref]
      exact (Finset.sum_insert (f := fun i' => D.loadNat v (D.C.xOf g i')) hnotmem).symm
    rw [h1, ← Nat.mul_assoc]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _)
      (D.colSlot_sum_loadNat_le sub.1 v g (D.colSlotOf sub.1 v g i))
  rw [Nat.mul_comm (S_scale * B) A_param]
  omega

private lemma packDem_lt_two_mul_SB (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl m : ℕ) :
    D.packDem sub v g sl m < 2 * (S_scale * B) := by
  have hSB : 0 < S_scale * B := Nat.mul_pos D.hS (lt_of_lt_of_le D.hu_pos D.huB)
  let inColThin (i : Fin (2 ^ ϱ)) : Bool :=
    !D.isZeroAct v g i && !affineColor ϱ (bitsToNat sub.2.1) sub.2.2 i.1 &&
      decide (D.colSlotOf sub.1 v g i = sl)
  have hinCol_iff : ∀ i, inColThin i = true ↔
      D.isZeroAct v g i = false ∧ affineColor ϱ (bitsToNat sub.2.1) sub.2.2 i.1 = false ∧
      D.colSlotOf sub.1 v g i = sl := fun i => by
    simp [inColThin, Bool.and_eq_true, and_assoc]
  have hperm_inj : Function.Injective (fun i : Fin (2 ^ ϱ) => (D.αPerm sub.1 i).1) :=
    fun a b h => (D.αPerm sub.1).injective (Fin.ext h)
  have hEq : D.packDem sub v g sl m =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
        inColThin i = true ∧
        (∑ i' ∈ Finset.univ.filter (fun i' => inColThin i' = true ∧ (D.αPerm sub.1 i').1 < (D.αPerm sub.1 i).1),
          D.loadNat v (D.C.xOf g i')) / (S_scale * B) = m),
        D.loadNat v (D.C.xOf g i) := by
    dsimp only [packDem]
    refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, hinCol_iff, packIdx, thinPref]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨h1, h2, h3⟩, ?_⟩
      rw [← h4]; congr 1
      refine Finset.sum_congr (Finset.ext fun i' => ?_) fun _ _ => rfl
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]; rw [h3]; tauto
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨h1, h2, h3, ?_⟩
      rw [← h4]; congr 1
      refine Finset.sum_congr (Finset.ext fun i' => ?_) fun _ _ => rfl
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]; rw [h3]; tauto
  rw [hEq]
  exact packDem_lt_two_mul hSB (fun i => (D.αPerm sub.1 i).1) hperm_inj inColThin
    (fun i => D.loadNat v (D.C.xOf g i)) (fun i => D.hload_le v (D.C.xOf g i)) m

private lemma packHalfCount_le_packDem (sub : SubParam ϱ) {v : Fin H} (hfr : D.C.isFrozen v = false)
    (g : Fin (2 ^ (μ - ϱ))) (sl m : ℕ) :
    S_scale * u * D.packHalfCount sub v g sl m ≤ D.packDem sub v g sl m := by
  dsimp only [packHalfCount, packDem]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hdvd := D.u_dvd_actWidthAt hfr g i
  have hmul : S_scale * u * (D.actWidthAt v g i / u) = S_scale * D.actWidthAt v g i := by
    rw [Nat.mul_assoc, Nat.mul_div_cancel' hdvd]
  rw [hmul]
  have h1 := D.actWidthAt_add_tethWidthAt hfr g i
  dsimp only [outWidth, inWidth] at h1
  exact le_trans (Nat.mul_le_mul_left S_scale (by omega)) (D.hload_ge v (D.C.xOf g i) hfr)

private def ttHalfCount (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl : ℕ)
    (rIdx : Fin (K1Of Δ)) : ℕ :=
  let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
  let aIdx : Fin Δ := ⟨rIdx.1 / K_rc (sAct Δ), Nat.div_lt_of_lt_mul (by
    have h := rIdx.2; dsimp only [K1Of] at h; rw [Nat.mul_comm]; exact h)⟩
  let rc : ℕ := rIdx.1 % K_rc (sAct Δ)
  match D.C.actInc v aIdx with
  | none => 0
  | some (e, isDst) =>
      if bitParity ϱ (φ &&& (D.C.shiftLo e).1) = true then 0
      else
        let v' := if isDst then D.C.src e else D.C.dst e
        let g' : Fin (2 ^ (μ - ϱ)) :=
          ⟨g.1 ^^^ (D.C.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.C.shiftHi e).2⟩
        match applyRelCode ϱ (sAct Δ) (depthOfSlot sl) (prefixOfSlot sl)
            (D.αPerm α (D.C.shiftLo e)).1 rc with
        | none => 0
        | some (j', p') =>
            let sl' := colSlot j' p'
            if v' = v ∧ g' = g ∧ sl' = sl then 0
            else
              ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
                  D.isZeroAct v g i = false ∧
                  affineColor ϱ φ b₀ i.1 = true ∧
                  D.colSlotOf α v g i = sl ∧
                  let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩
                  D.colSlotOf α v' g' i' = sl' ∧
                  relCodeOf ϱ (sAct Δ) (D.colDepth α v g i) (D.colDepth α v' g' i')
                    ((D.αPerm α i').1 >>> (ϱ - D.colDepth α v' g' i'))
                    (D.αPerm α (D.C.shiftLo e)).1 = rc),
                (D.edgeWidthAt e isDst g i / u)

private def greedyAssign (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl : ℕ) :
    Fin A_param → Option (Fin (K1Of Δ) × ℕ) :=
  (greedyLoop (S_scale * u)
    (fun rIdx => D.ttHalfCount sub v g sl rIdx)
    (fun m => D.packHalfCount sub v g sl m.1)
    (fun m => D.packDem sub v g sl m.1)).2.2.1

private def numPairsCol (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl : ℕ) : ℕ :=
  if D.C.isFrozen v then 0
  else ∑ m : Fin A_param, if (D.greedyAssign sub v g sl m).isSome then D.packHalfCount sub v g sl m.1 else 0

private def numPairs (sub : SubParam ϱ) : ℕ :=
  ∑ v : Fin H, ∑ g : Fin (2 ^ (μ - ϱ)), ∑ sl : Fin (2 * 2 ^ ϱ), D.numPairsCol sub v g sl.1

private def ttIntHalf (sub : SubParam ϱ) : ℕ :=
  let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
  ∑ e ∈ Finset.univ.filter (fun e => D.C.isActEdge e = true ∧ D.C.src e = D.C.dst e ∧
      (D.C.shiftHi e).1 = 0 ∧ bitParity ϱ (φ &&& (D.C.shiftLo e).1) = false),
    ∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ),
      let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩
      if affineColor ϱ φ b₀ i.1 = true ∧
         D.colSlotOf α (D.C.src e) g i = D.colSlotOf α (D.C.src e) g i' then
        D.width e (D.C.xOf g i)
      else 0

private def savedHalf (sub : SubParam ϱ) : ℕ :=
  D.ttIntHalf sub + D.numPairs sub * u

private def ttIntCol (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl : ℕ) : ℕ :=
  let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
  ∑ e ∈ Finset.univ.filter (fun e => D.C.isActEdge e = true ∧ D.C.src e = v ∧ D.C.dst e = v ∧
      (D.C.shiftHi e).1 = 0 ∧ bitParity ϱ (φ &&& (D.C.shiftLo e).1) = false),
    ∑ i : Fin (2 ^ ϱ),
      let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩
      if affineColor ϱ φ b₀ i.1 = true ∧ D.colSlotOf α v g i = sl ∧ D.colSlotOf α v g i' = sl then
        D.width e (D.C.xOf g i)
      else 0

private lemma sum_ttIntCol_eq (sub : SubParam ϱ) :
    (∑ v : Fin H, ∑ g : Fin (2 ^ (μ - ϱ)), ∑ sl : Fin (2 * 2 ^ ϱ), D.ttIntCol sub v g sl.1) =
    D.ttIntHalf sub := by
  dsimp only [ttIntCol, ttIntHalf]
  trans ∑ v : Fin H, ∑ e ∈ Finset.univ.filter (fun e => D.C.isActEdge e = true ∧ D.C.src e = v ∧ D.C.dst e = v ∧
      (D.C.shiftHi e).1 = 0 ∧ bitParity ϱ (bitsToNat sub.2.1 &&& (D.C.shiftLo e).1) = false),
      ∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ),
        let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩
        if affineColor ϱ (bitsToNat sub.2.1) sub.2.2 i.1 = true ∧
           D.colSlotOf sub.1 (D.C.src e) g i = D.colSlotOf sub.1 (D.C.src e) g i' then
          D.width e (D.C.xOf g i)
        else 0
  · refine Finset.sum_congr rfl fun v _ => ?_
    trans ∑ g : Fin (2 ^ (μ - ϱ)), ∑ e ∈ Finset.univ.filter (fun e => D.C.isActEdge e = true ∧ D.C.src e = v ∧ D.C.dst e = v ∧
        (D.C.shiftHi e).1 = 0 ∧ bitParity ϱ (bitsToNat sub.2.1 &&& (D.C.shiftLo e).1) = false),
        ∑ i : Fin (2 ^ ϱ),
          let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩
          if affineColor ϱ (bitsToNat sub.2.1) sub.2.2 i.1 = true ∧
             D.colSlotOf sub.1 (D.C.src e) g i = D.colSlotOf sub.1 (D.C.src e) g i' then
            D.width e (D.C.xOf g i)
          else 0
    · refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he => ?_
      have hsrc : D.C.src e = v := (Finset.mem_filter.mp he).2.2.1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      let sl₀ : Fin (2 * 2 ^ ϱ) := ⟨D.colSlotOf sub.1 v g i, D.colSlotOf_lt_two_mul sub.1 v g i⟩
      rw [Finset.sum_eq_single sl₀]
      · dsimp only [sl₀]; rw [hsrc]
        by_cases h : affineColor ϱ (bitsToNat sub.2.1) sub.2.2 i.1 = true ∧
            D.colSlotOf sub.1 v g i = D.colSlotOf sub.1 v g ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩
        · rw [if_pos ⟨h.1, rfl, h.2.symm⟩, if_pos h]
        · rw [if_neg (fun hc => h ⟨hc.1, hc.2.2.symm⟩), if_neg h]
      · intro sl _ hne; rw [if_neg (fun hc => hne (Fin.ext hc.2.1.symm))]
      · intro h; exact absurd (Finset.mem_univ sl₀) h
    · exact Finset.sum_comm
  · rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨v, h1, h2, h3, h4, h5⟩; exact ⟨h1, h2.trans h3.symm, h4, h5⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨D.C.src e, h1, rfl, h2.symm, h3, h4⟩
    · intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.2.1.symm.trans h2.2.1)

private lemma col_thick_thick_identity (sub : SubParam ϱ) {v : Fin H} (hfr : D.C.isFrozen v = false)
    (g : Fin (2 ^ (μ - ϱ))) (sl : Fin (2 * 2 ^ ϱ)) :
    2 * D.ttIntCol sub v g sl.1 + (∑ rIdx : Fin (K1Of Δ), D.ttHalfCount sub v g sl.1 rIdx) * u =
    ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
        affineColor ϱ (bitsToNat sub.2.1) sub.2.2 i.1 = true ∧ D.colSlotOf sub.1 v g i = sl.1),
      ∑ aIdx : Fin Δ, match D.C.actInc v aIdx with
      | none => 0
      | some (e, isDst) =>
          if bitParity ϱ (bitsToNat sub.2.1 &&& (D.C.shiftLo e).1) = false then
            D.edgeWidthAt e isDst g i
          else 0 := by
  let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
  -- First rewrite `∑ rIdx : Fin (K1Of Δ), ttHalfCount * u` using `finProdFinEquiv : Fin Δ × Fin (K_rc (sAct Δ)) ≃ Fin (K1Of Δ)`
  have hcross : (∑ rIdx : Fin (K1Of Δ), D.ttHalfCount sub v g sl.1 rIdx) * u =
      ∑ aIdx : Fin Δ, match D.C.actInc v aIdx with
      | none => 0
      | some (e, isDst) =>
          if bitParity ϱ (φ &&& (D.C.shiftLo e).1) = true then 0
          else
            let v' := if isDst then D.C.src e else D.C.dst e
            let g' : Fin (2 ^ (μ - ϱ)) := ⟨g.1 ^^^ (D.C.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.C.shiftHi e).2⟩
            ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
                affineColor ϱ φ b₀ i.1 = true ∧ D.colSlotOf α v g i = sl.1 ∧
                ¬(v' = v ∧ g' = g ∧
                  D.colSlotOf α v' g' ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩ = sl.1)),
              D.edgeWidthAt e isDst g i := by
    rw [Finset.sum_mul]
    let eK1 : Fin Δ × Fin (K_rc (sAct Δ)) ≃ Fin (K1Of Δ) :=
      finProdFinEquiv.trans (finCongr (rfl : Δ * K_rc (sAct Δ) = K1Of Δ))
    have hreidx : (∑ rIdx : Fin (K1Of Δ), D.ttHalfCount sub v g sl.1 rIdx * u) =
        ∑ p : Fin Δ × Fin (K_rc (sAct Δ)), D.ttHalfCount sub v g sl.1 (eK1 p) * u :=
      (Fintype.sum_equiv eK1
        (fun p => D.ttHalfCount sub v g sl.1 (eK1 p) * u)
        (fun rIdx : Fin (K1Of Δ) => D.ttHalfCount sub v g sl.1 rIdx * u) (fun _ => rfl)).symm
    rw [hreidx, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun aIdx _ => ?_
    have hdivmod : ∀ rc : Fin (K_rc (sAct Δ)),
        (eK1 (aIdx, rc)).1 / K_rc (sAct Δ) = aIdx.1 ∧
        (eK1 (aIdx, rc)).1 % K_rc (sAct Δ) = rc.1 := fun rc => by
      have hval : (eK1 (aIdx, rc)).1 = rc.1 + K_rc (sAct Δ) * aIdx.1 := rfl
      rw [hval]
      have hpos : 0 < K_rc (sAct Δ) := by unfold K_rc; have := Nat.one_le_two_pow (n := sAct Δ + 1); omega
      rw [Nat.add_mul_div_left rc.1 aIdx.1 hpos, Nat.div_eq_of_lt rc.2, zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt rc.2]; exact ⟨rfl, rfl⟩
    have hact_eq : ∀ (rc : Fin (K_rc (sAct Δ))) (hlt : (eK1 (aIdx, rc)).1 / K_rc (sAct Δ) < Δ),
        D.C.actInc v ⟨(eK1 (aIdx, rc)).1 / K_rc (sAct Δ), hlt⟩ = D.C.actInc v aIdx := fun rc hlt =>
      congrArg (D.C.actInc v) (Fin.ext (hdivmod rc).1)
    cases hinc : D.C.actInc v aIdx with
    | none =>
      refine Finset.sum_eq_zero fun rc _ => ?_
      dsimp only [ttHalfCount]
      rw [hact_eq rc _, hinc]; simp
    | some ep =>
      rcases ep with ⟨e, isDst⟩
      dsimp only
      by_cases hpar : bitParity ϱ (φ &&& (D.C.shiftLo e).1) = true
      · rw [if_pos hpar]
        refine Finset.sum_eq_zero fun rc _ => ?_
        dsimp only [ttHalfCount]
        rw [hact_eq rc _, hinc]; dsimp only; rw [if_pos hpar]; simp
      · rw [if_neg hpar]
        have hact := (D.C.hactInc_iff v hfr e isDst).mpr ⟨aIdx, hinc⟩
        have hstep_act : edgeStep Δ D_full (D.C.isTether e) = sAct Δ := by
          have ht : D.C.isTether e = false := by
            have ha := hact.1; dsimp only [SubCtx.isActEdge, SubCtx.isTether] at ha ⊢
            cases hs : D.C.isFrozen (D.C.src e) <;> cases hd : D.C.isFrozen (D.C.dst e) <;> simp_all
          rw [ht]; rfl
        let v' := if isDst then D.C.src e else D.C.dst e
        let g' : Fin (2 ^ (μ - ϱ)) := ⟨g.1 ^^^ (D.C.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.C.shiftHi e).2⟩
        have hrc_sum : ∀ rc : Fin (K_rc (sAct Δ)),
            D.ttHalfCount sub v g sl.1 (eK1 (aIdx, rc)) * u =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
                affineColor ϱ φ b₀ i.1 = true ∧ D.colSlotOf α v g i = sl.1 ∧
                ¬(v' = v ∧ g' = g ∧
                  D.colSlotOf α v' g' ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩ = sl.1) ∧
                relCodeOf ϱ (sAct Δ) (D.colDepth α v g i)
                  (D.colDepth α v' g' ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩)
                  ((D.αPerm α ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩).1 >>>
                    (ϱ - D.colDepth α v' g' ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩))
                  (D.αPerm α (D.C.shiftLo e)).1 = rc.1),
              D.edgeWidthAt e isDst g i := fun rc => by
          dsimp only [ttHalfCount]
          have hm : (eK1 (aIdx, rc)).1 % K_rc (sAct Δ) = rc.1 := (hdivmod rc).2
          rw [hact_eq rc _, hm, hinc]; dsimp only; rw [if_neg hpar]
          -- Helper: for any `i` with `colSlotOf α v g i = sl.1`, `applyRelCode` with `relCodeOf` yields `(j', p')`
          have happly_i : ∀ i : Fin (2 ^ ϱ), D.colSlotOf α v g i = sl.1 →
              let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩
              applyRelCode ϱ (sAct Δ) (depthOfSlot sl.1) (prefixOfSlot sl.1)
                (D.αPerm α (D.C.shiftLo e)).1
                (relCodeOf ϱ (sAct Δ) (D.colDepth α v g i) (D.colDepth α v' g' i')
                  ((D.αPerm α i').1 >>> (ϱ - D.colDepth α v' g' i')) (D.αPerm α (D.C.shiftLo e)).1) =
                some (D.colDepth α v' g' i', (D.αPerm α i').1 >>> (ϱ - D.colDepth α v' g' i')) := by
            intro i hsl i'
            rw [← hsl, D.depthOfSlot_colSlotOf, D.prefixOfSlot_colSlotOf]
            have hstep_i : D.colDepth α v g i ≤ D.colDepth α v' g' i' + sAct Δ ∧
                D.colDepth α v' g' i' ≤ D.colDepth α v g i + sAct Δ := by
              cases hb : isDst
              · have hsrc : D.C.src e = v := by simpa [hb] using hact.2
                have hv' : v' = D.C.dst e := by simp [v', hb]
                have hs := D.hcolStep α e g i
                rw [hstep_act, hsrc, ← hv'] at hs; exact hs
              · have hdst : D.C.dst e = v := by simpa [hb] using hact.2
                have hv' : v' = D.C.src e := by simp [v', hb]
                have hs := D.hcolStep α e g' i'
                have hg'' : (⟨g'.1 ^^^ (D.C.shiftHi e).1, Nat.xor_lt_two_pow g'.2 (D.C.shiftHi e).2⟩ : Fin (2 ^ (μ - ϱ))) = g := by
                  ext; dsimp only [g']; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                have hi'' : (⟨i'.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i'.2 (D.C.shiftLo e).2⟩ : Fin (2 ^ ϱ)) = i := by
                  ext; dsimp only [i']; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                rw [hstep_act, hdst, ← hv', hg'', hi''] at hs
                exact ⟨hs.2, hs.1⟩
            have hαi' : (D.αPerm α i').1 = (D.αPerm α i).1 ^^^ (D.αPerm α (D.C.shiftLo e)).1 :=
              D.hα_lin α i (D.C.shiftLo e)
            have hres := applyRelCode_relCodeOf (ϱ := ϱ) (sMax := sAct Δ)
              (a₁ := (D.αPerm α i).1) (τ_lo := (D.αPerm α (D.C.shiftLo e)).1)
              (D.hcolLoad α v g i).1 (D.hcolLoad α v' g' i').1 hstep_i.1 hstep_i.2
            simpa only [← hαi'] using hres
          cases hrc_app : applyRelCode ϱ (sAct Δ) (depthOfSlot sl.1) (prefixOfSlot sl.1)
              (D.αPerm α (D.C.shiftLo e)).1 rc.1 with
          | none =>
            simp only [zero_mul]
            symm; refine Finset.sum_eq_zero fun i hi => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have h1 := happly_i i hi.2.1; dsimp only at h1
            rw [hi.2.2.2, hrc_app] at h1; cases h1
          | some jp =>
            dsimp only
            by_cases hsame : v' = v ∧ g' = g ∧ colSlot jp.1 jp.2 = sl.1
            · rw [if_pos hsame, zero_mul]
              symm; refine Finset.sum_eq_zero fun i hi => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have h1 := happly_i i hi.2.1; dsimp only at h1
              rw [hi.2.2.2, hrc_app] at h1
              rcases Prod.mk.inj (Option.some.inj h1) with ⟨hj, hp⟩
              have hsl' : D.colSlotOf α v' g' ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩ = colSlot jp.1 jp.2 := by
                dsimp only [colSlotOf]; rw [hj, hp]
              exact absurd ⟨hsame.1, hsame.2.1, hsl'.trans hsame.2.2⟩ hi.2.2.1
            · rw [if_neg hsame, Finset.sum_mul]
              have hdvd_i : ∀ i : Fin (2 ^ ϱ), (D.edgeWidthAt e isDst g i / u) * u = D.edgeWidthAt e isDst g i := fun i => by
                dsimp only [edgeWidthAt]
                cases isDst <;> exact Nat.div_mul_cancel (D.hact_dvd e _ hact.1)
              simp_rw [hdvd_i]
              -- Two filtered sums differ only on `isZeroAct = true`, where `edgeWidthAt = 0`!
              rw [Finset.sum_filter, Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hcond : affineColor ϱ φ b₀ i.1 = true ∧ D.colSlotOf α v g i = sl.1 ∧
                  relCodeOf ϱ (sAct Δ) (D.colDepth α v g i)
                    (D.colDepth α v' g' ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩)
                    ((D.αPerm α ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩).1 >>>
                      (ϱ - D.colDepth α v' g' ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩))
                    (D.αPerm α (D.C.shiftLo e)).1 = rc.1
              · have h1 := happly_i i hcond.2.1; dsimp only at h1
                rw [hcond.2.2, hrc_app] at h1
                rcases Prod.mk.inj (Option.some.inj h1) with ⟨hj, hp⟩
                have hsl' : D.colSlotOf α v' g' ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩ = colSlot jp.1 jp.2 := by
                  dsimp only [colSlotOf]; rw [hj, hp]
                have hns : ¬(v' = v ∧ g' = g ∧
                    D.colSlotOf α v' g' ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩ = sl.1) := by
                  rw [hsl']; exact hsame
                by_cases hnz : D.isZeroAct v g i = false
                · rw [if_pos ⟨hnz, hcond.1, hcond.2.1, hsl', hcond.2.2⟩, if_pos ⟨hcond.1, hcond.2.1, hns, hcond.2.2⟩]
                · rw [if_neg (fun hc => hnz hc.1), if_pos ⟨hcond.1, hcond.2.1, hns, hcond.2.2⟩]
                  have hza : D.outWidth v (D.C.xOf g i) + D.inWidth v (D.C.xOf g i) = 0 := by
                    have ht : D.isZeroAct v g i = true := Bool.eq_true_of_not_eq_false hnz
                    dsimp only [isZeroAct] at ht; rw [hfr] at ht; simpa using ht
                  have hle : D.edgeWidthAt e isDst g i ≤ D.actWidthAt v g i := by
                    dsimp only [actWidthAt]
                    have := Finset.single_le_sum (f := fun j : Fin Δ => match D.C.actInc v j with
                      | none => 0 | some (e, b) => D.edgeWidthAt e b g i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ aIdx)
                    rwa [hinc] at this
                  have hle2 := D.actWidthAt_add_tethWidthAt hfr g i
                  omega
              · rw [if_neg (fun hc => hcond ⟨hc.2.1, hc.2.2.1, hc.2.2.2.2⟩),
                    if_neg (fun hc => hcond ⟨hc.1, hc.2.1, hc.2.2.2⟩)]
        simp_rw [hrc_sum]
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hc : affineColor ϱ φ b₀ i.1 = true ∧ D.colSlotOf α v g i = sl.1 ∧
            ¬(v' = v ∧ g' = g ∧
              D.colSlotOf α v' g' ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩ = sl.1)
        · rw [if_pos hc]
          have hstep_i : D.colDepth α v g i ≤ D.colDepth α v' g' ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩ + sAct Δ ∧
              D.colDepth α v' g' ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩ ≤ D.colDepth α v g i + sAct Δ := by
            cases hb : isDst
            · have hsrc : D.C.src e = v := by simpa [hb] using hact.2
              have hv' : v' = D.C.dst e := by simp [v', hb]
              have hs := D.hcolStep α e g i; rw [hstep_act, hsrc, ← hv'] at hs; exact hs
            · have hdst : D.C.dst e = v := by simpa [hb] using hact.2
              have hv' : v' = D.C.src e := by simp [v', hb]
              let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩
              have hs := D.hcolStep α e g' i'
              have hg'' : (⟨g'.1 ^^^ (D.C.shiftHi e).1, Nat.xor_lt_two_pow g'.2 (D.C.shiftHi e).2⟩ : Fin (2 ^ (μ - ϱ))) = g := by
                ext; dsimp only [g']; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
              have hi'' : (⟨i'.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i'.2 (D.C.shiftLo e).2⟩ : Fin (2 ^ ϱ)) = i := by
                ext; dsimp only [i']; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
              rw [hstep_act, hdst, ← hv', hg'', hi''] at hs; exact ⟨hs.2, hs.1⟩
          let rc₀ : Fin (K_rc (sAct Δ)) := ⟨relCodeOf ϱ (sAct Δ) (D.colDepth α v g i)
              (D.colDepth α v' g' ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩)
              ((D.αPerm α ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩).1 >>>
                (ϱ - D.colDepth α v' g' ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩))
              (D.αPerm α (D.C.shiftLo e)).1, relCodeOf_lt_K_rc hstep_i.1 hstep_i.2⟩
          rw [Finset.sum_eq_single rc₀]
          · exact if_pos ⟨hc.1, hc.2.1, hc.2.2, rfl⟩
          · intro rc _ hne; exact if_neg fun h => hne (Fin.ext h.2.2.2.symm)
          · intro h; exact absurd (Finset.mem_univ rc₀) h
        · rw [if_neg hc]
          exact Finset.sum_eq_zero fun rc _ => if_neg fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
  -- Next show `2 * ttIntCol` equals the complementary same-colony thick-thick sum over `aIdx`
  have hint : 2 * D.ttIntCol sub v g sl.1 =
      ∑ aIdx : Fin Δ, match D.C.actInc v aIdx with
      | none => 0
      | some (e, isDst) =>
          if bitParity ϱ (φ &&& (D.C.shiftLo e).1) = true then 0
          else
            let v' := if isDst then D.C.src e else D.C.dst e
            let g' : Fin (2 ^ (μ - ϱ)) := ⟨g.1 ^^^ (D.C.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.C.shiftHi e).2⟩
            ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
                affineColor ϱ φ b₀ i.1 = true ∧ D.colSlotOf α v g i = sl.1 ∧
                (v' = v ∧ g' = g ∧
                  D.colSlotOf α v' g' ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩ = sl.1)),
              D.edgeWidthAt e isDst g i := by
    let F_e (e : Fin E) (isDst : Bool) : ℕ :=
      if bitParity ϱ (φ &&& (D.C.shiftLo e).1) = true then 0
      else
        let v' := if isDst then D.C.src e else D.C.dst e
        let g' : Fin (2 ^ (μ - ϱ)) := ⟨g.1 ^^^ (D.C.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.C.shiftHi e).2⟩
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
            affineColor ϱ φ b₀ i.1 = true ∧ D.colSlotOf α v g i = sl.1 ∧
            (v' = v ∧ g' = g ∧
              D.colSlotOf α v' g' ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩ = sl.1)),
          D.edgeWidthAt e isDst g i
    -- Re-index `aIdx : Fin Δ` as `(e, isDst)` with `isActEdge e` and incident to `v`
    let S := Finset.univ.filter (fun aIdx : Fin Δ => (D.C.actInc v aIdx).isSome)
    let T := Finset.univ.filter (fun ep : Fin E × Bool =>
      D.C.isActEdge ep.1 = true ∧ (if ep.2 then D.C.dst ep.1 = v else D.C.src ep.1 = v))
    have hbij : (∑ aIdx : Fin Δ, match D.C.actInc v aIdx with | none => 0 | some (e, isDst) => F_e e isDst) =
        ∑ ep ∈ T, F_e ep.1 ep.2 := by
      have h1 : (∑ aIdx : Fin Δ, match D.C.actInc v aIdx with | none => 0 | some (e, isDst) => F_e e isDst) =
          ∑ aIdx ∈ S, match D.C.actInc v aIdx with | none => 0 | some (e, isDst) => F_e e isDst := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun aIdx : Fin Δ => (D.C.actInc v aIdx).isSome = true)]
        have hz : (∑ aIdx ∈ Finset.univ.filter (fun aIdx : Fin Δ => ¬(D.C.actInc v aIdx).isSome = true),
            match D.C.actInc v aIdx with | none => 0 | some (e, isDst) => F_e e isDst) = 0 :=
          Finset.sum_eq_zero fun aIdx ha => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            cases h : D.C.actInc v aIdx <;> simp [h] at ha ⊢
        rw [hz, add_zero]
      rw [h1]
      refine Finset.sum_bij (fun aIdx ha => (D.C.actInc v aIdx).get (Finset.mem_filter.mp ha).2) ?_ ?_ ?_ ?_
      · intro aIdx ha
        have hs := (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.C.hactInc_iff v hfr _ _).mpr ⟨aIdx, (Option.some_get hs).symm⟩⟩
      · intro a₁ h₁ a₂ h₂ hEq
        have hs₁ := (Finset.mem_filter.mp h₁).2; have hs₂ := (Finset.mem_filter.mp h₂).2
        exact D.C.hactInc_inj v a₁ a₂ _ ((Option.some_get hs₁).symm.trans (congrArg some hEq)) (Option.some_get hs₂).symm
      · intro ep hep
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hep
        obtain ⟨aIdx, haIdx⟩ := (D.C.hactInc_iff v hfr ep.1 ep.2).mp hep
        refine ⟨aIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [haIdx]⟩, by simp [haIdx]⟩
      · intro aIdx ha
        have hs := (Finset.mem_filter.mp ha).2
        have hopt := Option.some_get hs
        generalize hval : (D.C.actInc v aIdx).get hs = p at hopt ⊢
        rw [← hopt]
    change 2 * D.ttIntCol sub v g sl.1 = ∑ aIdx : Fin Δ, match D.C.actInc v aIdx with
      | none => 0 | some (e, isDst) => F_e e isDst
    rw [hbij, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fintype.sum_bool, two_mul, ↓reduceIte, Bool.false_eq_true]
    congr 1
    · -- `isDst = true` (`dst e = v`): reindex `i ↦ i ^^^ shiftLo e`
      dsimp only [ttIntCol, F_e]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hg_iff : (⟨g.1 ^^^ (D.C.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.C.shiftHi e).2⟩ : Fin (2 ^ (μ - ϱ))) = g ↔
          (D.C.shiftHi e).1 = 0 := by
        constructor
        · intro h; have hv := congrArg Fin.val h; dsimp only at hv
          have := congrArg (g.1 ^^^ ·) hv; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this; exact this
        · intro h; ext; simp [h]
      by_cases hcond : D.C.isActEdge e = true ∧ D.C.src e = v ∧ D.C.dst e = v ∧
          (D.C.shiftHi e).1 = 0 ∧ bitParity ϱ (φ &&& (D.C.shiftLo e).1) = false
      · rw [if_pos hcond, if_pos ⟨hcond.1, hcond.2.2.1⟩, if_neg (by simp [hcond.2.2.2.2])]
        rw [Finset.sum_filter]
        let sw : Equiv.Perm (Fin (2 ^ ϱ)) :=
          { toFun := fun i => ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩
            invFun := fun i => ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩
            left_inv := fun i => Fin.ext (by dsimp; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
            right_inv := fun i => Fin.ext (by dsimp; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]) }
        refine Fintype.sum_equiv sw _ _ fun i => ?_
        have hx : xorVec (D.C.xOf g (sw i)) (D.C.shift e) = D.C.xOf g i := by
          rw [D.C.xOf_xor_shift]
          congr 1
          · ext; simp [hcond.2.2.2.1]
          · exact sw.left_inv i
        have hcol_sw : affineColor ϱ φ b₀ (sw i).1 = affineColor ϱ φ b₀ i.1 := by
          change affineColor ϱ φ b₀ (i.1 ^^^ (D.C.shiftLo e).1) = affineColor ϱ φ b₀ i.1
          rw [affineColor_xor, hcond.2.2.2.2, Bool.xor_false]
        have hsw2 : (⟨(sw i).1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow (sw i).2 (D.C.shiftLo e).2⟩ : Fin (2 ^ ϱ)) = i :=
          sw.left_inv i
        have hg_eq : (⟨g.1 ^^^ (D.C.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.C.shiftHi e).2⟩ : Fin (2 ^ (μ - ϱ))) = g :=
          hg_iff.mpr hcond.2.2.2.1
        dsimp only [edgeWidthAt]
        simp only [↓reduceIte, hcond.2.1, hx, hcol_sw, hsw2, hg_eq, true_and]
        change (if affineColor ϱ φ b₀ i.1 = true ∧ D.colSlotOf α v g i = sl.1 ∧ D.colSlotOf α v g (sw i) = sl.1
            then D.width e (D.C.xOf g i) else 0) =
          if affineColor ϱ φ b₀ i.1 = true ∧ D.colSlotOf α v g (sw i) = sl.1 ∧ D.colSlotOf α v g i = sl.1
            then D.width e (D.C.xOf g i) else 0
        by_cases hc : affineColor ϱ φ b₀ i.1 = true ∧ D.colSlotOf α v g i = sl.1 ∧ D.colSlotOf α v g (sw i) = sl.1
        · rw [if_pos hc, if_pos ⟨hc.1, hc.2.2, hc.2.1⟩]
        · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.2, h.2.1⟩)]
      · rw [if_neg hcond]
        by_cases h1 : D.C.isActEdge e = true ∧ D.C.dst e = v
        · rw [if_pos h1]
          by_cases hpar : bitParity ϱ (φ &&& (D.C.shiftLo e).1) = true
          · rw [if_pos hpar]
          · rw [if_neg hpar]; symm; refine Finset.sum_eq_zero fun i hi => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte, hg_iff] at hi
            exact absurd ⟨h1.1, hi.2.2.1, h1.2, hi.2.2.2.1, Bool.eq_false_iff.mpr hpar⟩ hcond
        · rw [if_neg h1]
    · -- `isDst = false` (`src e = v`): direct match with `ttIntCol`
      dsimp only [ttIntCol, F_e]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hg_iff : (⟨g.1 ^^^ (D.C.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.C.shiftHi e).2⟩ : Fin (2 ^ (μ - ϱ))) = g ↔
          (D.C.shiftHi e).1 = 0 := by
        constructor
        · intro h; have hv := congrArg Fin.val h; dsimp only at hv
          have := congrArg (g.1 ^^^ ·) hv; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this; exact this
        · intro h; ext; simp [h]
      by_cases hcond : D.C.isActEdge e = true ∧ D.C.src e = v ∧ D.C.dst e = v ∧
          (D.C.shiftHi e).1 = 0 ∧ bitParity ϱ (φ &&& (D.C.shiftLo e).1) = false
      · rw [if_pos hcond, if_pos ⟨hcond.1, hcond.2.1⟩, if_neg (by simp [hcond.2.2.2.2])]
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => ?_
        have hg_eq : (⟨g.1 ^^^ (D.C.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.C.shiftHi e).2⟩ : Fin (2 ^ (μ - ϱ))) = g :=
          hg_iff.mpr hcond.2.2.2.1
        dsimp only [edgeWidthAt]
        simp only [Bool.false_eq_true, ↓reduceIte, hcond.2.2.1, hg_eq, true_and]
        rfl
      · rw [if_neg hcond]
        by_cases h1 : D.C.isActEdge e = true ∧ D.C.src e = v
        · rw [if_pos h1]
          by_cases hpar : bitParity ϱ (φ &&& (D.C.shiftLo e).1) = true
          · rw [if_pos hpar]
          · rw [if_neg hpar]; symm; refine Finset.sum_eq_zero fun i hi => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true, ↓reduceIte, hg_iff] at hi
            exact absurd ⟨h1.1, h1.2, hi.2.2.1, hi.2.2.2.1, Bool.eq_false_iff.mpr hpar⟩ hcond
        · rw [if_neg h1]
  rw [hint, hcross, ← Finset.sum_add_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun aIdx _ => ?_
  cases hinc : D.C.actInc v aIdx with
  | none => simp
  | some ep =>
    rcases ep with ⟨e, isDst⟩
    dsimp only
    by_cases hpar : bitParity ϱ (φ &&& (D.C.shiftLo e).1) = true
    · rw [if_pos hpar, if_pos hpar, add_zero]
      symm; refine Finset.sum_eq_zero fun i _ => if_neg (by dsimp only [φ] at hpar; rw [hpar]; decide)
    · have hpf : bitParity ϱ (φ &&& (D.C.shiftLo e).1) = false := Bool.eq_false_iff.mpr hpar
      rw [if_neg hpar, if_neg hpar]
      dsimp only [φ] at hpf; simp_rw [if_pos hpf]
      let P (i : Fin (2 ^ ϱ)) : Prop :=
        (if isDst then D.C.src e else D.C.dst e) = v ∧
        (⟨g.1 ^^^ (D.C.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.C.shiftHi e).2⟩ : Fin (2 ^ (μ - ϱ))) = g ∧
        D.colSlotOf α (if isDst then D.C.src e else D.C.dst e)
          ⟨g.1 ^^^ (D.C.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.C.shiftHi e).2⟩
          ⟨i.1 ^^^ (D.C.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.C.shiftLo e).2⟩ = sl.1
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun i : Fin (2 ^ ϱ) => affineColor ϱ φ b₀ i.1 = true ∧ D.colSlotOf α v g i = sl.1) P]
      congr 1 <;> (congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]; tauto)

/-! ### Global Sum Identities and Expectation Bound -/

private def Xval : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e => D.C.isActEdge e = true),
    ∑ x : Fin μ → Bool, D.width e x

private def Tval : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e => D.C.isTether e = true),
    ∑ x : Fin μ → Bool, D.width e x

private noncomputable def ZqVal : ℝ :=
  (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = true),
    ∑ x : Fin μ → Bool, (D.loadNat v x : ℝ)) / (S_scale : ℝ)

private noncomputable def EextraVal : ℝ :=
  (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
    ∑ x : Fin μ → Bool,
      ((D.loadNat v x - S_scale * (D.outWidth v x + D.inWidth v x) : ℕ) : ℝ)) /
    (S_scale : ℝ)

private lemma ZqVal_nonneg : 0 ≤ D.ZqVal :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Nat.cast_nonneg _)

private lemma EextraVal_nonneg : 0 ≤ D.EextraVal :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Nat.cast_nonneg _)

private lemma sum_xOf_eq {M : Type*} [AddCommMonoid M] (f : (Fin μ → Bool) → M) :
    (∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ), f (D.C.xOf g i)) = ∑ x : Fin μ → Bool, f x := by
  trans ∑ p : Fin (2 ^ (μ - ϱ)) × Fin (2 ^ ϱ), f (D.C.xOf p.1 p.2)
  · exact (Fintype.sum_prod_type (fun p : Fin (2 ^ (μ - ϱ)) × Fin (2 ^ ϱ) => f (D.C.xOf p.1 p.2))).symm
  · exact Fintype.sum_equiv D.C.xOfEquiv (fun p => f (D.C.xOf p.1 p.2)) f (fun _ => rfl)

private lemma sum_xor_shift_eq {M : Type*} [AddCommMonoid M] (e : Fin E) (f : (Fin μ → Bool) → M) :
    (∑ x : Fin μ → Bool, f (xorVec x (D.C.shift e))) = ∑ x : Fin μ → Bool, f x := by
  let sw : Equiv.Perm (Fin μ → Bool) :=
    { toFun := fun x => xorVec x (D.C.shift e)
      invFun := fun x => xorVec x (D.C.shift e)
      left_inv := fun x => xorVec_self_right x (D.C.shift e)
      right_inv := fun x => xorVec_self_right x (D.C.shift e) }
  exact Fintype.sum_equiv sw _ _ fun _ => rfl

private lemma actWidthAt_eq_sum_act {v : Fin H} (hfr : D.C.isFrozen v = false)
    (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) :
    D.actWidthAt v g i =
      (∑ e ∈ Finset.univ.filter (fun e => D.C.isActEdge e = true ∧ D.C.src e = v), D.width e (D.C.xOf g i)) +
      (∑ e ∈ Finset.univ.filter (fun e => D.C.isActEdge e = true ∧ D.C.dst e = v),
        D.width e (xorVec (D.C.xOf g i) (D.C.shift e))) := by
  let S := Finset.univ.filter (fun aIdx : Fin Δ => (D.C.actInc v aIdx).isSome)
  let T := Finset.univ.filter (fun ep : Fin E × Bool =>
    D.C.isActEdge ep.1 = true ∧ (if ep.2 then D.C.dst ep.1 = v else D.C.src ep.1 = v))
  have h1 : D.actWidthAt v g i = ∑ ep ∈ T, D.edgeWidthAt ep.1 ep.2 g i := by
    have hA : D.actWidthAt v g i = ∑ aIdx ∈ S, match D.C.actInc v aIdx with
        | none => 0 | some (e, isDst) => D.edgeWidthAt e isDst g i := by
      dsimp only [actWidthAt, S]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun aIdx : Fin Δ => (D.C.actInc v aIdx).isSome = true)]
      have hz : (∑ aIdx ∈ Finset.univ.filter (fun aIdx : Fin Δ => ¬(D.C.actInc v aIdx).isSome = true),
          match D.C.actInc v aIdx with | none => 0 | some (e, isDst) => D.edgeWidthAt e isDst g i) = 0 :=
        Finset.sum_eq_zero fun aIdx ha => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          cases h : D.C.actInc v aIdx <;> simp [h] at ha ⊢
      rw [hz, add_zero]
    rw [hA]
    refine Finset.sum_bij (fun aIdx ha => (D.C.actInc v aIdx).get (Finset.mem_filter.mp ha).2) ?_ ?_ ?_ ?_
    · intro aIdx ha
      have hs := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.C.hactInc_iff v hfr _ _).mpr ⟨aIdx, (Option.some_get hs).symm⟩⟩
    · intro a₁ h₁ a₂ h₂ hEq
      have hs₁ := (Finset.mem_filter.mp h₁).2; have hs₂ := (Finset.mem_filter.mp h₂).2
      exact D.C.hactInc_inj v a₁ a₂ _ ((Option.some_get hs₁).symm.trans (congrArg some hEq)) (Option.some_get hs₂).symm
    · intro ep hep
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hep
      obtain ⟨aIdx, haIdx⟩ := (D.C.hactInc_iff v hfr ep.1 ep.2).mp hep
      refine ⟨aIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [haIdx]⟩, by simp [haIdx]⟩
    · intro aIdx ha
      have hs := (Finset.mem_filter.mp ha).2
      have hopt := Option.some_get hs
      generalize hval : (D.C.actInc v aIdx).get hs = p at hopt ⊢
      rw [← hopt]
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fintype.sum_bool, edgeWidthAt, Finset.sum_filter]
  rw [add_comm]; simp

private lemma tethWidthAt_eq_sum_teth (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) :
    D.tethWidthAt v g i =
      (∑ e ∈ Finset.univ.filter (fun e => D.C.isTether e = true ∧ D.C.src e = v), D.width e (D.C.xOf g i)) +
      (∑ e ∈ Finset.univ.filter (fun e => D.C.isTether e = true ∧ D.C.dst e = v),
        D.width e (xorVec (D.C.xOf g i) (D.C.shift e))) := by
  let S := Finset.univ.filter (fun tIdx : Fin D_full => (D.C.tethInc v tIdx).isSome)
  let T := Finset.univ.filter (fun ep : Fin E × Bool =>
    D.C.isTether ep.1 = true ∧ (if ep.2 then D.C.dst ep.1 = v else D.C.src ep.1 = v))
  have h1 : D.tethWidthAt v g i = ∑ ep ∈ T, D.edgeWidthAt ep.1 ep.2 g i := by
    have hA : D.tethWidthAt v g i = ∑ tIdx ∈ S, match D.C.tethInc v tIdx with
        | none => 0 | some (e, isDst) => D.edgeWidthAt e isDst g i := by
      dsimp only [tethWidthAt, S]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun tIdx : Fin D_full => (D.C.tethInc v tIdx).isSome = true)]
      have hz : (∑ tIdx ∈ Finset.univ.filter (fun tIdx : Fin D_full => ¬(D.C.tethInc v tIdx).isSome = true),
          match D.C.tethInc v tIdx with | none => 0 | some (e, isDst) => D.edgeWidthAt e isDst g i) = 0 :=
        Finset.sum_eq_zero fun tIdx ht => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          cases h : D.C.tethInc v tIdx <;> simp [h] at ht ⊢
      rw [hz, add_zero]
    rw [hA]
    refine Finset.sum_bij (fun tIdx ht => (D.C.tethInc v tIdx).get (Finset.mem_filter.mp ht).2) ?_ ?_ ?_ ?_
    · intro tIdx ht
      have hs := (Finset.mem_filter.mp ht).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.C.htethInc_iff v _ _).mpr ⟨tIdx, (Option.some_get hs).symm⟩⟩
    · intro t₁ h₁ t₂ h₂ hEq
      have hs₁ := (Finset.mem_filter.mp h₁).2; have hs₂ := (Finset.mem_filter.mp h₂).2
      exact D.C.htethInc_inj v t₁ t₂ _ ((Option.some_get hs₁).symm.trans (congrArg some hEq)) (Option.some_get hs₂).symm
    · intro ep hep
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hep
      obtain ⟨tIdx, htIdx⟩ := (D.C.htethInc_iff v ep.1 ep.2).mp hep
      refine ⟨tIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [htIdx]⟩, by simp [htIdx]⟩
    · intro tIdx ht
      have hs := (Finset.mem_filter.mp ht).2
      have hopt := Option.some_get hs
      generalize hval : (D.C.tethInc v tIdx).get hs = p at hopt ⊢
      rw [← hopt]
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fintype.sum_bool, edgeWidthAt, Finset.sum_filter]
  rw [add_comm]; simp

private lemma sum_actWidthAt_eq_two_X :
    (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
      ∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ), D.actWidthAt v g i) = 2 * D.Xval := by
  calc (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
          ∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ), D.actWidthAt v g i)
      = ∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
          ∑ x : Fin μ → Bool,
            ((∑ e ∈ Finset.univ.filter (fun e => D.C.isActEdge e = true ∧ D.C.src e = v), D.width e x) +
             (∑ e ∈ Finset.univ.filter (fun e => D.C.isActEdge e = true ∧ D.C.dst e = v),
                D.width e (xorVec x (D.C.shift e)))) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have h1 : ∀ g i, D.actWidthAt v g i =
            (∑ e ∈ Finset.univ.filter (fun e => D.C.isActEdge e = true ∧ D.C.src e = v), D.width e (D.C.xOf g i)) +
            (∑ e ∈ Finset.univ.filter (fun e => D.C.isActEdge e = true ∧ D.C.dst e = v),
              D.width e (xorVec (D.C.xOf g i) (D.C.shift e))) := fun g i =>
          D.actWidthAt_eq_sum_act (Finset.mem_filter.mp hv).2 g i
        simp_rw [h1]
        exact D.sum_xOf_eq (fun x =>
          (∑ e ∈ Finset.univ.filter (fun e => D.C.isActEdge e = true ∧ D.C.src e = v), D.width e x) +
          (∑ e ∈ Finset.univ.filter (fun e => D.C.isActEdge e = true ∧ D.C.dst e = v),
            D.width e (xorVec x (D.C.shift e))))
    _ = (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
          ∑ e ∈ Finset.univ.filter (fun e => D.C.isActEdge e = true ∧ D.C.src e = v),
            ∑ x : Fin μ → Bool, D.width e x) +
        (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
          ∑ e ∈ Finset.univ.filter (fun e => D.C.isActEdge e = true ∧ D.C.dst e = v),
            ∑ x : Fin μ → Bool, D.width e (xorVec x (D.C.shift e))) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ (α := Fin μ → Bool))]
    _ = D.Xval + D.Xval := by
        congr 1
        · rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨v, _, h1, _⟩; exact h1
            · intro h1; refine ⟨D.C.src e, ?_, h1, rfl⟩
              dsimp only [SubCtx.isActEdge] at h1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1.1
          · intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.2.symm.trans h2.2)
        · simp_rw [D.sum_xor_shift_eq]
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨v, _, h1, _⟩; exact h1
            · intro h1; refine ⟨D.C.dst e, ?_, h1, rfl⟩
              dsimp only [SubCtx.isActEdge] at h1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1.2
          · intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    _ = 2 * D.Xval := (two_mul D.Xval).symm

private lemma sum_tethWidthAt_eq_T :
    (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
      ∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ), D.tethWidthAt v g i) = D.Tval := by
  calc (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
          ∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ), D.tethWidthAt v g i)
      = ∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
          ∑ x : Fin μ → Bool,
            ((∑ e ∈ Finset.univ.filter (fun e => D.C.isTether e = true ∧ D.C.src e = v), D.width e x) +
             (∑ e ∈ Finset.univ.filter (fun e => D.C.isTether e = true ∧ D.C.dst e = v),
                D.width e (xorVec x (D.C.shift e)))) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        simp_rw [D.tethWidthAt_eq_sum_teth v]
        exact D.sum_xOf_eq (fun x =>
          (∑ e ∈ Finset.univ.filter (fun e => D.C.isTether e = true ∧ D.C.src e = v), D.width e x) +
          (∑ e ∈ Finset.univ.filter (fun e => D.C.isTether e = true ∧ D.C.dst e = v),
            D.width e (xorVec x (D.C.shift e))))
    _ = (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
          ∑ e ∈ Finset.univ.filter (fun e => D.C.isTether e = true ∧ D.C.src e = v),
            ∑ x : Fin μ → Bool, D.width e x) +
        (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
          ∑ e ∈ Finset.univ.filter (fun e => D.C.isTether e = true ∧ D.C.dst e = v),
            ∑ x : Fin μ → Bool, D.width e x) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ (α := Fin μ → Bool)),
          D.sum_xor_shift_eq]
    _ = (∑ e ∈ Finset.univ.filter (fun e => D.C.isTether e = true ∧ D.C.isFrozen (D.C.src e) = false),
          ∑ x : Fin μ → Bool, D.width e x) +
        (∑ e ∈ Finset.univ.filter (fun e => D.C.isTether e = true ∧ D.C.isFrozen (D.C.dst e) = false),
          ∑ x : Fin μ → Bool, D.width e x) := by
        congr 1
        · rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨v, hv, ht, hs⟩ => ⟨ht, hs ▸ hv⟩, fun ⟨ht, hs⟩ => ⟨D.C.src e, hs, ht, rfl⟩⟩
          · intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.2.symm.trans h2.2)
        · rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨v, hv, ht, hd⟩ => ⟨ht, hd ▸ hv⟩, fun ⟨ht, hd⟩ => ⟨D.C.dst e, hd, ht, rfl⟩⟩
          · intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    _ = D.Tval := by
        rw [← Finset.sum_union]
        · refine Finset.sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [SubCtx.isTether]
          cases hs : D.C.isFrozen (D.C.src e) <;> cases hd : D.C.isFrozen (D.C.dst e) <;> simp
        · rw [Finset.disjoint_left]; intro e h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          dsimp only [SubCtx.isTether] at h1 h2
          cases hs : D.C.isFrozen (D.C.src e) <;> cases hd : D.C.isFrozen (D.C.dst e) <;> simp_all

private lemma sum_loadNat_div_S :
    (∑ v : Fin H, ∑ x : Fin μ → Bool, (D.loadNat v x : ℝ)) / (S_scale : ℝ) =
    2 * (D.Xval : ℝ) + (D.Tval : ℝ) + D.ZqVal + D.EextraVal := by
  have hS_pos : (0 : ℝ) < (S_scale : ℝ) := Nat.cast_pos.mpr D.hS
  have hsplit_v : (∑ v : Fin H, ∑ x : Fin μ → Bool, (D.loadNat v x : ℝ)) =
      (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = true), ∑ x : Fin μ → Bool, (D.loadNat v x : ℝ)) +
      (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false), ∑ x : Fin μ → Bool, (D.loadNat v x : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin H => D.C.isFrozen v = true)]
    congr 1; refine Finset.sum_congr (Finset.ext fun v => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
  have hact_sum : (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
      ∑ x : Fin μ → Bool, (D.loadNat v x : ℝ)) =
      (S_scale : ℝ) * (2 * (D.Xval : ℝ) + (D.Tval : ℝ)) +
      (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
        ∑ x : Fin μ → Bool, ((D.loadNat v x - S_scale * (D.outWidth v x + D.inWidth v x) : ℕ) : ℝ)) := by
    have hpt : ∀ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false), ∀ x : Fin μ → Bool,
        (D.loadNat v x : ℝ) = (S_scale : ℝ) * ((D.outWidth v x + D.inWidth v x : ℕ) : ℝ) +
          ((D.loadNat v x - S_scale * (D.outWidth v x + D.inWidth v x) : ℕ) : ℝ) := by
      intro v hv x
      have hge := D.hload_ge v x (Finset.mem_filter.mp hv).2
      have hnat : D.loadNat v x = S_scale * (D.outWidth v x + D.inWidth v x) +
          (D.loadNat v x - S_scale * (D.outWidth v x + D.inWidth v x)) := by
        dsimp only [outWidth, inWidth]; omega
      exact_mod_cast hnat
    have hnat_sum : (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
        ∑ x : Fin μ → Bool, (D.outWidth v x + D.inWidth v x)) = 2 * D.Xval + D.Tval := by
      rw [← D.sum_actWidthAt_eq_two_X, ← D.sum_tethWidthAt_eq_T, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← D.sum_xOf_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => (D.actWidthAt_add_tethWidthAt (Finset.mem_filter.mp hv).2 g i).symm
    calc (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false), ∑ x : Fin μ → Bool, (D.loadNat v x : ℝ))
        = ∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
            ∑ x : Fin μ → Bool, ((S_scale : ℝ) * ((D.outWidth v x + D.inWidth v x : ℕ) : ℝ) +
              ((D.loadNat v x - S_scale * (D.outWidth v x + D.inWidth v x) : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun x _ => hpt v hv x
      _ = (S_scale : ℝ) * ((∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
            ∑ x : Fin μ → Bool, (D.outWidth v x + D.inWidth v x) : ℕ) : ℝ) +
          (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
            ∑ x : Fin μ → Bool, ((D.loadNat v x - S_scale * (D.outWidth v x + D.inWidth v x) : ℕ) : ℝ)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 2
          push_cast; simp_rw [Finset.sum_add_distrib]
      _ = _ := by rw [hnat_sum]; push_cast; ring
  rw [hsplit_v, hact_sum]
  dsimp only [ZqVal, EextraVal]
  field_simp [ne_of_gt hS_pos]
  ring

private def activeCols (α : Fin (2 ^ ϱ - 1)) : Finset (Fin H × Fin (2 ^ (μ - ϱ)) × Fin (2 * 2 ^ ϱ)) :=
  Finset.univ.filter fun c => D.C.isFrozen c.1 = false ∧ ∃ i : Fin (2 ^ ϱ), D.colSlotOf α c.1 c.2.1 i = c.2.2.1

private lemma per_col_saved_lower (sub : SubParam ϱ) {v : Fin H} (hfr : D.C.isFrozen v = false)
    (g : Fin (2 ^ (μ - ϱ))) (sl : Fin (2 * 2 ^ ϱ)) :
    let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
    let tethThin := ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
        D.isZeroAct v g i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧ D.colSlotOf α v g i = sl.1),
      D.tethWidthAt v g i
    let extraThin := ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
        D.isZeroAct v g i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧ D.colSlotOf α v g i = sl.1),
      (D.loadNat v (D.C.xOf g i) - S_scale * (D.outWidth v (D.C.xOf g i) + D.inWidth v (D.C.xOf g i)))
    (1 / 2 : ℝ) * (((2 * D.ttIntCol sub v g sl.1 + (∑ rIdx, D.ttHalfCount sub v g sl.1 rIdx) * u : ℕ) : ℝ) -
        |∑ i : Fin (2 ^ ϱ),
          (if D.colSlotOf α v g i = sl.1 then (D.actWidthAt v g i : ℝ) else 0) * affineSign ϱ φ b₀ i.1|) -
      (2 * (K1Of Δ : ℝ) * (B : ℝ)) - (tethThin : ℝ) - (extraThin : ℝ) / (S_scale : ℝ) ≤
      (D.ttIntCol sub v g sl.1 : ℝ) + ((D.numPairsCol sub v g sl.1 * u : ℕ) : ℝ) := by
  intro α φ b₀ tethThin extraThin
  let TK := ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
      affineColor ϱ φ b₀ i.1 = true ∧ D.colSlotOf α v g i = sl.1), D.actWidthAt v g i
  let TN := ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
      affineColor ϱ φ b₀ i.1 = false ∧ D.colSlotOf α v g i = sl.1), D.actWidthAt v g i
  have hTT_le_TK : 2 * D.ttIntCol sub v g sl.1 + (∑ rIdx : Fin (K1Of Δ), D.ttHalfCount sub v g sl.1 rIdx) * u ≤ TK := by
    rw [D.col_thick_thick_identity sub hfr g sl]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only [actWidthAt]; refine Finset.sum_le_sum fun aIdx _ => ?_
    cases D.C.actInc v aIdx with
    | none => exact le_refl 0
    | some ep => dsimp only; split_ifs <;> omega
  have hpack_biUnion : Finset.univ.biUnion (fun m : Fin A_param => Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
      D.isZeroAct v g i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧
      D.colSlotOf α v g i = sl.1 ∧ D.packIdx sub v g i = m.1)) =
      Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
        D.isZeroAct v g i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧ D.colSlotOf α v g i = sl.1) := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, h⟩ => ⟨h.1, h.2.1, h.2.2.1⟩,
      fun ⟨h1, h2, h3⟩ => ⟨⟨D.packIdx sub v g i, D.packIdx_lt_A_of_act sub hfr g i h1⟩, h1, h2, h3, rfl⟩⟩
  have hpack_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin A_param))
      (fun m : Fin A_param => Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
        D.isZeroAct v g i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧
        D.colSlotOf α v g i = sl.1 ∧ D.packIdx sub v g i = m.1)) := by
    intro m₁ _ m₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (Fin.ext (h1.2.2.2.symm.trans h2.2.2.2))
  have hTN_nz : TN = ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
      D.isZeroAct v g i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧ D.colSlotOf α v g i = sl.1),
      D.actWidthAt v g i := by
    dsimp only [TN]; rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h23 : affineColor ϱ φ b₀ i.1 = false ∧ D.colSlotOf α v g i = sl.1
    · by_cases hnz : D.isZeroAct v g i = false
      · rw [if_pos h23, if_pos ⟨hnz, h23.1, h23.2⟩]
      · rw [if_pos h23, if_neg (fun h => hnz h.1)]
        have hza : D.outWidth v (D.C.xOf g i) + D.inWidth v (D.C.xOf g i) = 0 := by
          have ht : D.isZeroAct v g i = true := Bool.eq_true_of_not_eq_false hnz
          dsimp only [isZeroAct] at ht; rw [hfr] at ht; simpa using ht
        have := D.actWidthAt_add_tethWidthAt hfr g i; omega
    · rw [if_neg h23, if_neg (fun h => h23 ⟨h.2.1, h.2.2⟩)]
  have hTN_eq : (∑ m : Fin A_param, D.packHalfCount sub v g sl.1 m.1) * u = TN := by
    rw [Finset.sum_mul, hTN_nz]
    dsimp only [packHalfCount]
    have h1 : ∀ m : Fin A_param, (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
        D.isZeroAct v g i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧
        D.colSlotOf α v g i = sl.1 ∧ D.packIdx sub v g i = m.1),
        D.actWidthAt v g i / u) * u =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
          D.isZeroAct v g i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧
          D.colSlotOf α v g i = sl.1 ∧ D.packIdx sub v g i = m.1), D.actWidthAt v g i := fun m => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Nat.div_mul_cancel (D.u_dvd_actWidthAt hfr g i)
    refine (Finset.sum_congr rfl fun m _ => h1 m).trans ?_
    rw [← Finset.sum_biUnion hpack_disj, hpack_biUnion]
  have hDem_eq : ∑ m : Fin A_param, D.packDem sub v g sl.1 m.1 = S_scale * TN + S_scale * tethThin + extraThin := by
    dsimp only [packDem]; rw [← Finset.sum_biUnion hpack_disj, hpack_biUnion, hTN_nz]
    dsimp only [tethThin, extraThin]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := D.actWidthAt_add_tethWidthAt hfr g i
    have hge := D.hload_ge v (D.C.xOf g i) hfr
    have hmul : S_scale * D.actWidthAt v g i + S_scale * D.tethWidthAt v g i =
        S_scale * (D.outWidth v (D.C.xOf g i) + D.inWidth v (D.C.xOf g i)) := by
      rw [← Nat.mul_add, h1]
    dsimp only [outWidth, inWidth] at hmul ⊢; omega
  have hgap_eq : (TK : ℝ) - (TN : ℝ) =
      ∑ i : Fin (2 ^ ϱ), (if D.colSlotOf α v g i = sl.1 then (D.actWidthAt v g i : ℝ) else 0) * affineSign ϱ φ b₀ i.1 := by
    dsimp only [TK, TN]; push_cast
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [affineSign]
    by_cases hsl : D.colSlotOf α v g i = sl.1
    · cases affineColor ϱ φ b₀ i.1 <;> simp [hsl]
    · simp [hsl]
  have hcb := col_pairing_lower_bound (A := A_param) (K₁ := K1Of Δ) (S_scale := S_scale) (B := B) (u := u)
    D.hS D.hu_pos (fun rIdx => D.ttHalfCount sub v g sl.1 rIdx) (fun m => D.packHalfCount sub v g sl.1 m.1)
    (fun m => D.packDem sub v g sl.1 m.1) (fun m => D.packHalfCount_le_packDem sub hfr g sl.1 m.1)
    (fun m => D.packDem_lt_two_mul_SB sub v g sl.1 m.1)
    (2 * D.ttIntCol sub v g sl.1) TK TN tethThin extraThin hTT_le_TK hTN_eq hDem_eq
  dsimp only at hcb
  rw [hgap_eq] at hcb
  have hhalf : ((2 * D.ttIntCol sub v g sl.1 : ℕ) : ℝ) / 2 = (D.ttIntCol sub v g sl.1 : ℝ) := by push_cast; ring
  have hpair : ((∑ m : Fin A_param, if ((greedyLoop (S_scale * u) (fun rIdx => D.ttHalfCount sub v g sl.1 rIdx)
      (fun m => D.packHalfCount sub v g sl.1 m.1) (fun m => D.packDem sub v g sl.1 m.1)).2.2.1 m).isSome = true
      then D.packHalfCount sub v g sl.1 m.1 else 0) * u) = D.numPairsCol sub v g sl.1 * u := by
    dsimp only [numPairsCol, greedyAssign]; rw [hfr]; rfl
  rw [hhalf, hpair] at hcb
  exact hcb

private lemma per_sub_saved_lower (sub : SubParam ϱ) :
    let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
    let AC := D.activeCols α
    let TTsum : ℕ := ∑ c ∈ AC,
      (2 * D.ttIntCol sub c.1 c.2.1 c.2.2.1 +
        (∑ rIdx : Fin (K1Of Δ), D.ttHalfCount sub c.1 c.2.1 c.2.2.1 rIdx) * u)
    let GapSum : ℝ := ∑ c ∈ AC,
      |∑ i : Fin (2 ^ ϱ),
        (if D.colSlotOf α c.1 c.2.1 i = c.2.2.1 then (D.actWidthAt c.1 c.2.1 i : ℝ) else 0) *
          affineSign ϱ φ b₀ i.1|
    (1 / 2 : ℝ) * ((TTsum : ℝ) - GapSum) -
      (2 * (K1Of Δ : ℝ) * (B : ℝ)) * (AC.card : ℝ) - (D.Tval : ℝ) - D.EextraVal ≤
      (D.savedHalf sub : ℝ) := by
  intro α φ b₀ AC TTsum GapSum
  have hS_pos : (0 : ℝ) < (S_scale : ℝ) := Nat.cast_pos.mpr D.hS
  have hsum_ineq := Finset.sum_le_sum fun c (hc : c ∈ AC) =>
    D.per_col_saved_lower sub (Finset.mem_filter.mp hc).2.1 c.2.1 c.2.2
  have hsub_AC : AC ⊆ (Finset.univ.filter fun v : Fin H => D.C.isFrozen v = false) ×ˢ
      ((Finset.univ : Finset (Fin (2 ^ (μ - ϱ)))) ×ˢ (Finset.univ : Finset (Fin (2 * 2 ^ ϱ)))) := by
    intro ⟨v, g, sl⟩ hc; simp only [AC, activeCols, Finset.mem_filter, Finset.mem_univ, true_and] at hc; simp [hc.1]
  have hrhs_le : (∑ c ∈ AC, ((D.ttIntCol sub c.1 c.2.1 c.2.2.1 : ℝ) + ((D.numPairsCol sub c.1 c.2.1 c.2.2.1 * u : ℕ) : ℝ))) ≤
      (D.savedHalf sub : ℝ) := by
    have hnat : (∑ c ∈ AC, (D.ttIntCol sub c.1 c.2.1 c.2.2.1 + D.numPairsCol sub c.1 c.2.1 c.2.2.1 * u)) ≤
        D.savedHalf sub := by
      dsimp only [savedHalf]; rw [← D.sum_ttIntCol_eq sub, Finset.sum_add_distrib]
      apply Nat.add_le_add
      · calc _ ≤ ∑ c : Fin H × Fin (2 ^ (μ - ϱ)) × Fin (2 * 2 ^ ϱ), D.ttIntCol sub c.1 c.2.1 c.2.2.1 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
          _ = _ := by rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
      · calc _ ≤ ∑ c : Fin H × Fin (2 ^ (μ - ϱ)) × Fin (2 * 2 ^ ϱ), D.numPairsCol sub c.1 c.2.1 c.2.2.1 * u :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
          _ = D.numPairs sub * u := by
              rw [← Finset.sum_mul, Fintype.sum_prod_type]; dsimp only [numPairs]; congr 1
              refine Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    have hcast : (∑ c ∈ AC, ((D.ttIntCol sub c.1 c.2.1 c.2.2.1 : ℝ) + ((D.numPairsCol sub c.1 c.2.1 c.2.2.1 * u : ℕ) : ℝ))) =
        ((∑ c ∈ AC, (D.ttIntCol sub c.1 c.2.1 c.2.2.1 + D.numPairsCol sub c.1 c.2.1 c.2.2.1 * u) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast]; exact_mod_cast hnat
  have hcol_part : ∀ (f : Fin H → Fin (2 ^ (μ - ϱ)) → Fin (2 ^ ϱ) → ℕ),
      (∑ c ∈ AC, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
          D.isZeroAct c.1 c.2.1 i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧ D.colSlotOf α c.1 c.2.1 i = c.2.2.1),
        f c.1 c.2.1 i) ≤
      ∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
        ∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ), f v g i := fun f => by
    let S_all : Finset (Fin H × Fin (2 ^ (μ - ϱ)) × Fin (2 * 2 ^ ϱ)) :=
      (Finset.univ.filter fun v : Fin H => D.C.isFrozen v = false) ×ˢ
        ((Finset.univ : Finset (Fin (2 ^ (μ - ϱ)))) ×ˢ (Finset.univ : Finset (Fin (2 * 2 ^ ϱ))))
    have h1 : (∑ c ∈ AC, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
          D.isZeroAct c.1 c.2.1 i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧ D.colSlotOf α c.1 c.2.1 i = c.2.2.1),
        f c.1 c.2.1 i) ≤
        ∑ c ∈ AC, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf α c.1 c.2.1 i = c.2.2.1),
          f c.1 c.2.1 i :=
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2.2⟩)
        fun _ _ _ => Nat.zero_le _
    have h2 : (∑ c ∈ AC, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf α c.1 c.2.1 i = c.2.2.1),
          f c.1 c.2.1 i) ≤
        ∑ c ∈ S_all, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf α c.1 c.2.1 i = c.2.2.1),
          f c.1 c.2.1 i :=
      Finset.sum_le_sum_of_subset_of_nonneg (s := AC) (t := S_all) hsub_AC fun _ _ _ => Nat.zero_le _
    have h3 : (∑ c ∈ S_all, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf α c.1 c.2.1 i = c.2.2.1),
          f c.1 c.2.1 i) =
        ∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
          ∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ), f v g i := by
      dsimp only [S_all]
      rw [Finset.sum_product]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_product]; refine Finset.sum_congr rfl fun g _ => ?_
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single ⟨D.colSlotOf α v g i, D.colSlotOf_lt_two_mul α v g i⟩]
      · simp
      · intro sl _ hne; rw [if_neg (fun h => hne (Fin.ext h.symm))]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact le_trans (le_trans h1 h2) (le_of_eq h3)
  have hteth_le : (∑ c ∈ AC, ((∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
        D.isZeroAct c.1 c.2.1 i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧ D.colSlotOf α c.1 c.2.1 i = c.2.2.1),
      D.tethWidthAt c.1 c.2.1 i : ℕ) : ℝ)) ≤ (D.Tval : ℝ) := by
    have hnat := le_trans (hcol_part D.tethWidthAt) (le_of_eq D.sum_tethWidthAt_eq_T)
    exact_mod_cast hnat
  have hextra_le : (∑ c ∈ AC, ((∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
        D.isZeroAct c.1 c.2.1 i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧ D.colSlotOf α c.1 c.2.1 i = c.2.2.1),
      (D.loadNat c.1 (D.C.xOf c.2.1 i) - S_scale * (D.outWidth c.1 (D.C.xOf c.2.1 i) + D.inWidth c.1 (D.C.xOf c.2.1 i))) : ℕ) : ℝ) / (S_scale : ℝ)) ≤
      D.EextraVal := by
    rw [← Finset.sum_div]; dsimp only [EextraVal]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hS_pos)
    have hnat := hcol_part (fun v g i => D.loadNat v (D.C.xOf g i) - S_scale * (D.outWidth v (D.C.xOf g i) + D.inWidth v (D.C.xOf g i)))
    have hrew : (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
        ∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ),
          (D.loadNat v (D.C.xOf g i) - S_scale * (D.outWidth v (D.C.xOf g i) + D.inWidth v (D.C.xOf g i)))) =
        ∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
          ∑ x : Fin μ → Bool, (D.loadNat v x - S_scale * (D.outWidth v x + D.inWidth v x)) :=
      Finset.sum_congr rfl fun v _ => D.sum_xOf_eq (fun x => D.loadNat v x - S_scale * (D.outWidth v x + D.inWidth v x))
    rw [hrew] at hnat; exact_mod_cast hnat
  have hlhs : ∑ c ∈ AC,
      ((1 / 2 : ℝ) * (((2 * D.ttIntCol sub c.1 c.2.1 c.2.2.1 + (∑ rIdx, D.ttHalfCount sub c.1 c.2.1 c.2.2.1 rIdx) * u : ℕ) : ℝ) -
          |∑ i : Fin (2 ^ ϱ), (if D.colSlotOf α c.1 c.2.1 i = c.2.2.1 then (D.actWidthAt c.1 c.2.1 i : ℝ) else 0) * affineSign ϱ φ b₀ i.1|) -
        (2 * (K1Of Δ : ℝ) * (B : ℝ)) -
        ((∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.isZeroAct c.1 c.2.1 i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧ D.colSlotOf α c.1 c.2.1 i = c.2.2.1), D.tethWidthAt c.1 c.2.1 i : ℕ) : ℝ) -
        ((∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.isZeroAct c.1 c.2.1 i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧ D.colSlotOf α c.1 c.2.1 i = c.2.2.1),
          (D.loadNat c.1 (D.C.xOf c.2.1 i) - S_scale * (D.outWidth c.1 (D.C.xOf c.2.1 i) + D.inWidth c.1 (D.C.xOf c.2.1 i))) : ℕ) : ℝ) / (S_scale : ℝ)) =
      (1 / 2 : ℝ) * ((TTsum : ℝ) - GapSum) - (2 * (K1Of Δ : ℝ) * (B : ℝ)) * (AC.card : ℝ) -
      (∑ c ∈ AC, ((∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.isZeroAct c.1 c.2.1 i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧ D.colSlotOf α c.1 c.2.1 i = c.2.2.1), D.tethWidthAt c.1 c.2.1 i : ℕ) : ℝ)) -
      (∑ c ∈ AC, ((∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.isZeroAct c.1 c.2.1 i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧ D.colSlotOf α c.1 c.2.1 i = c.2.2.1),
        (D.loadNat c.1 (D.C.xOf c.2.1 i) - S_scale * (D.outWidth c.1 (D.C.xOf c.2.1 i) + D.inWidth c.1 (D.C.xOf c.2.1 i))) : ℕ) : ℝ) / (S_scale : ℝ)) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, TTsum, GapSum]
    push_cast; ring
  linarith

private lemma avg_TT_lower (α : Fin (2 ^ ϱ - 1)) :
    (1 / 2 : ℝ) * (D.Xval : ℝ) ≤
    (∑ φv : Fin ϱ → Bool, ∑ b₀ : Bool,
      ((∑ c ∈ D.activeCols α,
        (2 * D.ttIntCol (α, φv, b₀) c.1 c.2.1 c.2.2.1 +
          (∑ rIdx, D.ttHalfCount (α, φv, b₀) c.1 c.2.1 c.2.2.1 rIdx) * u) : ℕ) : ℝ)) /
      ((2 * 2 ^ ϱ : ℕ) : ℝ) := by
  have hmix3b := (halving_mixing.2.2.1 ϱ D.C.hϱ).2
  let ePhi : (Fin ϱ → Bool) ≃ Fin (2 ^ ϱ) :=
    { toFun := fun v => ⟨bitsToNat v, bitsToNat_lt v⟩
      invFun := fun m => natToBits m.1
      left_inv := fun v => natToBits_bitsToNat v
      right_inv := fun m => Fin.ext (bitsToNat_natToBits m.2) }
  have hTT_eq : ∀ (φv : Fin ϱ → Bool) (b₀ : Bool),
      (∑ c ∈ D.activeCols α,
        (2 * D.ttIntCol (α, φv, b₀) c.1 c.2.1 c.2.2.1 +
          (∑ rIdx, D.ttHalfCount (α, φv, b₀) c.1 c.2.1 c.2.2.1 rIdx) * u)) =
      ∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
        ∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ),
          ∑ aIdx : Fin Δ, match D.C.actInc v aIdx with
          | none => 0
          | some (e, isDst) =>
              if bitParity ϱ (bitsToNat φv &&& (D.C.shiftLo e).1) = false ∧
                 affineColor ϱ (bitsToNat φv) b₀ i.1 = true then
                D.edgeWidthAt e isDst g i
              else 0 := by
    intro φv b₀
    have hstep1 : ∀ c ∈ D.activeCols α,
        2 * D.ttIntCol (α, φv, b₀) c.1 c.2.1 c.2.2.1 +
          (∑ rIdx, D.ttHalfCount (α, φv, b₀) c.1 c.2.1 c.2.2.1 rIdx) * u =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf α c.1 c.2.1 i = c.2.2.1),
          ∑ aIdx : Fin Δ, match D.C.actInc c.1 aIdx with
          | none => 0
          | some (e, isDst) =>
              if bitParity ϱ (bitsToNat φv &&& (D.C.shiftLo e).1) = false ∧
                 affineColor ϱ (bitsToNat φv) b₀ i.1 = true then
                D.edgeWidthAt e isDst c.2.1 i
              else 0 := by
      intro c hc
      rw [D.col_thick_thick_identity (α, φv, b₀) (Finset.mem_filter.mp hc).2.1 c.2.1 c.2.2]
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hsl : D.colSlotOf α c.1 c.2.1 i = c.2.2.1
      · rw [if_pos hsl]
        by_cases hc2 : affineColor ϱ (bitsToNat φv) b₀ i.1 = true
        · rw [if_pos ⟨hc2, hsl⟩]
          refine Finset.sum_congr rfl fun aIdx _ => ?_
          cases D.C.actInc c.1 aIdx with | none => rfl | some ep => simp [hc2]
        · rw [if_neg (fun h => hc2 h.1)]
          symm; refine Finset.sum_eq_zero fun aIdx _ => ?_
          cases D.C.actInc c.1 aIdx with | none => rfl | some ep => simp [hc2]
      · rw [if_neg (fun h => hsl h.2), if_neg hsl]
    rw [Finset.sum_congr rfl hstep1]
    have hsub : D.activeCols α ⊆ (Finset.univ.filter fun v => D.C.isFrozen v = false) ×ˢ (Finset.univ ×ˢ Finset.univ) := by
      intro ⟨v, g, sl⟩ hc; simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and] at hc; simp [hc.1]
    rw [Finset.sum_subset hsub (fun ⟨v, g, sl⟩ hv hnot => Finset.sum_eq_zero fun i hi => by
      exfalso; apply hnot
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_product.mp hv).1).2,
        i, (Finset.mem_filter.mp hi).2⟩)]
    rw [Finset.sum_product]; refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_product]; refine Finset.sum_congr rfl fun g _ => ?_
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single ⟨D.colSlotOf α v g i, D.colSlotOf_lt_two_mul α v g i⟩]
    · simp
    · intro sl _ hne; rw [if_neg (fun h => hne (Fin.ext h.symm))]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hTT_eq]
  have hprod : (∑ φv : Fin ϱ → Bool, ∑ b₀ : Bool,
      ((∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
        ∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ), ∑ aIdx : Fin Δ,
          match D.C.actInc v aIdx with
          | none => 0
          | some (e, isDst) =>
              if bitParity ϱ (bitsToNat φv &&& (D.C.shiftLo e).1) = false ∧
                 affineColor ϱ (bitsToNat φv) b₀ i.1 = true then
                D.edgeWidthAt e isDst g i else 0 : ℕ) : ℝ)) =
      ∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
        ∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ), ∑ aIdx : Fin Δ,
          match D.C.actInc v aIdx with
          | none => (0 : ℝ)
          | some (e, isDst) =>
              ∑ pb : (Fin ϱ → Bool) × Bool,
                if bitParity ϱ (bitsToNat pb.1 &&& (D.C.shiftLo e).1) = false ∧
                   affineColor ϱ (bitsToNat pb.1) pb.2 i.1 = true then
                  (D.edgeWidthAt e isDst g i : ℝ) else 0 := by
    trans ∑ pb : (Fin ϱ → Bool) × Bool,
        ∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
          ∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ), ∑ aIdx : Fin Δ,
            match D.C.actInc v aIdx with
            | none => (0 : ℝ)
            | some (e, isDst) =>
                if bitParity ϱ (bitsToNat pb.1 &&& (D.C.shiftLo e).1) = false ∧
                   affineColor ϱ (bitsToNat pb.1) pb.2 i.1 = true then
                  (D.edgeWidthAt e isDst g i : ℝ) else 0
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun φv _ => Finset.sum_congr rfl fun b₀ _ => ?_
      push_cast; refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun g _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun aIdx _ => ?_
      cases D.C.actInc v aIdx with | none => simp | some ep => dsimp only; split_ifs <;> simp
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun aIdx _ => ?_
      cases D.C.actInc v aIdx with | none => simp | some ep => rfl
  rw [hprod, Finset.sum_div]
  have hterm : ∀ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
      (1 / 4 : ℝ) * ((∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ), D.actWidthAt v g i : ℕ) : ℝ) ≤
      (∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ), ∑ aIdx : Fin Δ,
        match D.C.actInc v aIdx with
        | none => (0 : ℝ)
        | some (e, isDst) =>
            ∑ pb : (Fin ϱ → Bool) × Bool,
              if bitParity ϱ (bitsToNat pb.1 &&& (D.C.shiftLo e).1) = false ∧
                 affineColor ϱ (bitsToNat pb.1) pb.2 i.1 = true then
                (D.edgeWidthAt e isDst g i : ℝ) else 0) / ((2 * 2 ^ ϱ : ℕ) : ℝ) := by
    intro v _
    simp_rw [Finset.sum_div]; push_cast; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun g _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    dsimp only [actWidthAt]; push_cast; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun aIdx _ => ?_
    cases D.C.actInc v aIdx with
    | none => simp
    | some ep =>
      rcases ep with ⟨e, isDst⟩
      dsimp only
      have hpb_eq : (∑ pb : (Fin ϱ → Bool) × Bool,
          if bitParity ϱ (bitsToNat pb.1 &&& (D.C.shiftLo e).1) = false ∧
             affineColor ϱ (bitsToNat pb.1) pb.2 i.1 = true then
            (D.edgeWidthAt e isDst g i : ℝ) else 0) =
          ((Finset.univ.filter fun pb : Fin (2 ^ ϱ) × Bool =>
            bitParity ϱ (pb.1.1 &&& (D.C.shiftLo e).1) = false ∧
            affineColor ϱ pb.1.1 pb.2 i.1 = true).card : ℝ) * (D.edgeWidthAt e isDst g i : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1; exact_mod_cast Finset.card_bij (fun (pb : (Fin ϱ → Bool) × Bool) _ => (ePhi pb.1, pb.2))
          (fun pb hpb => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpb ⊢; exact hpb)
          (fun (a : (Fin ϱ → Bool) × Bool) _ (b : (Fin ϱ → Bool) × Bool) _ h =>
            Prod.ext (ePhi.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)
          (fun pb hpb => ⟨(ePhi.symm pb.1, pb.2), by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpb ⊢
            simpa [ePhi, bitsToNat_natToBits pb.1.2] using hpb,
            Prod.ext (ePhi.apply_symm_apply pb.1) rfl⟩)
      have h2r_cast : (2 : ℝ) * (2 : ℝ) ^ ϱ = ((2 * 2 ^ ϱ : ℕ) : ℝ) := by push_cast; rfl
      rw [hpb_eq, mul_div_right_comm, h2r_cast]
      exact mul_le_mul_of_nonneg_right (hmix3b i.1 (D.C.shiftLo e).1 i.2 (D.C.shiftLo e).2) (Nat.cast_nonneg _)
  have htot := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at htot
  have hcast_X : (∑ v ∈ Finset.univ.filter (fun v => D.C.isFrozen v = false),
      ((∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ), D.actWidthAt v g i : ℕ) : ℝ)) = 2 * (D.Xval : ℝ) := by
    have := D.sum_actWidthAt_eq_two_X; exact_mod_cast this
  rw [hcast_X] at htot; linarith

private lemma avg_Gap_upper (α : Fin (2 ^ ϱ - 1)) :
    (∑ φv : Fin ϱ → Bool, ∑ b₀ : Bool,
      ∑ c ∈ D.activeCols α,
        |∑ i : Fin (2 ^ ϱ),
          (if D.colSlotOf α c.1 c.2.1 i = c.2.2.1 then (D.actWidthAt c.1 c.2.1 i : ℝ) else 0) *
            affineSign ϱ (bitsToNat φv) b₀ i.1|) / ((2 * 2 ^ ϱ : ℕ) : ℝ) ≤
    (1 / 4 : ℝ) * (D.Xval : ℝ) + 2 * (B : ℝ) * ((D.activeCols α).card : ℝ) := by
  have hr_pos : 0 < 2 ^ ϱ := Nat.two_pow_pos ϱ
  have h2r_pos : (0 : ℝ) < ((2 * 2 ^ ϱ : ℕ) : ℝ) := by positivity
  have hmix3a := (halving_mixing.2.2.1 ϱ D.C.hϱ).1
  let ePhi : (Fin ϱ → Bool) ≃ Fin (2 ^ ϱ) :=
    { toFun := fun v => ⟨bitsToNat v, bitsToNat_lt v⟩
      invFun := fun m => natToBits m.1
      left_inv := fun v => natToBits_bitsToNat v
      right_inv := fun m => Fin.ext (bitsToNat_natToBits m.2) }
  let S := (Finset.univ (α := (Fin ϱ → Bool) × Bool)) ×ˢ D.activeCols α
  let f (p : ((Fin ϱ → Bool) × Bool) × (Fin H × Fin (2 ^ (μ - ϱ)) × Fin (2 * 2 ^ ϱ))) : ℝ :=
    ∑ i : Fin (2 ^ ϱ),
      (if D.colSlotOf α p.2.1 p.2.2.1 i = p.2.2.2.1 then (D.actWidthAt p.2.1 p.2.2.1 i : ℝ) else 0) *
        affineSign ϱ (bitsToNat p.1.1) p.1.2 i.1
  have hcs := cauchy_schwarz_abs_sum S f
  have hScard : (S.card : ℝ) = ((2 * 2 ^ ϱ : ℕ) : ℝ) * ((D.activeCols α).card : ℝ) := by
    simp only [S, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
    push_cast; ring
  have hLHS_eq : ∑ p ∈ S, |f p| =
      ∑ φv : Fin ϱ → Bool, ∑ b₀ : Bool, ∑ c ∈ D.activeCols α, |f ((φv, b₀), c)| := by
    dsimp only [S]; rw [Finset.sum_product, Fintype.sum_prod_type]
  have hsq_eq : (∑ p ∈ S, (f p) ^ 2) / ((2 * 2 ^ ϱ : ℕ) : ℝ) ≤ 2 * (B : ℝ) * (D.Xval : ℝ) := by
    have hswap : ∑ p ∈ S, (f p) ^ 2 = ∑ c ∈ D.activeCols α, ∑ φ : Fin (2 ^ ϱ), ∑ b₀ : Bool,
        (∑ i : Fin (2 ^ ϱ),
          (if D.colSlotOf α c.1 c.2.1 i = c.2.2.1 then (D.actWidthAt c.1 c.2.1 i : ℝ) else 0) *
            affineSign ϱ φ.1 b₀ i.1) ^ 2 := by
      dsimp only [S]; rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fintype.sum_prod_type]
      exact Fintype.sum_equiv ePhi _ _ fun φv => by simp [ePhi, f]
    rw [hswap, Finset.sum_div]
    have hmix_c : (∑ c ∈ D.activeCols α, (∑ φ : Fin (2 ^ ϱ), ∑ b₀ : Bool,
        (∑ i : Fin (2 ^ ϱ),
          (if D.colSlotOf α c.1 c.2.1 i = c.2.2.1 then (D.actWidthAt c.1 c.2.1 i : ℝ) else 0) *
            affineSign ϱ φ.1 b₀ i.1) ^ 2) / ((2 * 2 ^ ϱ : ℕ) : ℝ)) =
        ∑ c ∈ D.activeCols α, ∑ i : Fin (2 ^ ϱ),
          (if D.colSlotOf α c.1 c.2.1 i = c.2.2.1 then (D.actWidthAt c.1 c.2.1 i : ℝ) else 0) ^ 2 :=
      Finset.sum_congr rfl fun c _ => hmix3a (fun i =>
        if D.colSlotOf α c.1 c.2.1 i = c.2.2.1 then (D.actWidthAt c.1 c.2.1 i : ℝ) else 0)
    rw [hmix_c]
    have hterm_le : ∀ c ∈ D.activeCols α,
        ∑ i : Fin (2 ^ ϱ), (if D.colSlotOf α c.1 c.2.1 i = c.2.2.1 then (D.actWidthAt c.1 c.2.1 i : ℝ) else 0) ^ 2 ≤
        (B : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf α c.1 c.2.1 i = c.2.2.1),
          (D.actWidthAt c.1 c.2.1 i : ℝ) := by
      intro c hc
      have hfr : D.C.isFrozen c.1 = false := (Finset.mem_filter.mp hc).2.1
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hsl : D.colSlotOf α c.1 c.2.1 i = c.2.2.1
      · rw [if_pos hsl, sq]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (D.actWidthAt_le_B hfr c.2.1 i)) (Nat.cast_nonneg _)
      · simp [hsl]
    refine le_trans (Finset.sum_le_sum hterm_le) ?_
    rw [← Finset.mul_sum]
    have hsum_le : (∑ c ∈ D.activeCols α,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf α c.1 c.2.1 i = c.2.2.1),
          (D.actWidthAt c.1 c.2.1 i : ℝ)) ≤ 2 * (D.Xval : ℝ) := by
      have hnat : (∑ c ∈ D.activeCols α,
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf α c.1 c.2.1 i = c.2.2.1),
            D.actWidthAt c.1 c.2.1 i) ≤ 2 * D.Xval := by
        rw [← D.sum_actWidthAt_eq_two_X]
        have hsub : D.activeCols α ⊆ (Finset.univ.filter fun v => D.C.isFrozen v = false) ×ˢ (Finset.univ ×ˢ Finset.univ) := by
          intro ⟨v, g, sl⟩ hc; simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and] at hc; simp [hc.1]
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _) (le_of_eq ?_)
        rw [Finset.sum_product]; refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_product]; refine Finset.sum_congr rfl fun g _ => ?_
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single ⟨D.colSlotOf α v g i, D.colSlotOf_lt_two_mul α v g i⟩]
        · simp
        · intro sl _ hne; rw [if_neg (fun h => hne (Fin.ext h.symm))]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact_mod_cast hnat
    have := mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg B)
    linarith
  have hdiv_sq : ((∑ p ∈ S, |f p|) / ((2 * 2 ^ ϱ : ℕ) : ℝ)) ^ 2 ≤
      2 * (((D.activeCols α).card : ℝ) * (B : ℝ)) * (D.Xval : ℝ) := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos h2r_pos)]
    have h1 : (S.card : ℝ) * ∑ p ∈ S, (f p) ^ 2 =
        ((2 * 2 ^ ϱ : ℕ) : ℝ) ^ 2 * (((D.activeCols α).card : ℝ) * ((∑ p ∈ S, (f p) ^ 2) / ((2 * 2 ^ ϱ : ℕ) : ℝ))) := by
      rw [hScard]; field_simp [ne_of_gt h2r_pos]
    have h2 : ((D.activeCols α).card : ℝ) * ((∑ p ∈ S, (f p) ^ 2) / ((2 * 2 ^ ϱ : ℕ) : ℝ)) ≤
        2 * (((D.activeCols α).card : ℝ) * (B : ℝ)) * (D.Xval : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsq_eq (Nat.cast_nonneg (D.activeCols α).card); linarith
    nlinarith [sq_nonneg ((2 * 2 ^ ϱ : ℕ) : ℝ)]
  have hfinal := le_trans (Real.le_sqrt_of_sq_le hdiv_sq)
    (sqrt_two_mul_le (D.Xval : ℝ) (((D.activeCols α).card : ℝ) * (B : ℝ)) (Nat.cast_nonneg _) (by positivity))
  rw [hLHS_eq] at hfinal
  linarith

private lemma activeCols_card_le_colCount (α : Fin (2 ^ ϱ - 1)) :
    (D.activeCols α).card ≤
    ∑ v : Fin H, ∑ g : Fin (2 ^ (μ - ϱ)),
      (Finset.univ.image fun i : Fin (2 ^ ϱ) =>
        (D.colDepth α v g i, (D.αPerm α i).1 >>> (ϱ - D.colDepth α v g i))).card := by
  let T := Finset.univ.biUnion fun v : Fin H =>
    Finset.univ.biUnion fun g : Fin (2 ^ (μ - ϱ)) =>
      (Finset.univ.image fun i : Fin (2 ^ ϱ) =>
        (D.colDepth α v g i, (D.αPerm α i).1 >>> (ϱ - D.colDepth α v g i))).image fun jp => (v, g, jp)
  have hcard_T : T.card ≤ ∑ v : Fin H, ∑ g : Fin (2 ^ (μ - ϱ)),
      (Finset.univ.image fun i : Fin (2 ^ ϱ) =>
        (D.colDepth α v g i, (D.αPerm α i).1 >>> (ϱ - D.colDepth α v g i))).card :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ =>
      le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
  refine le_trans ?_ hcard_T
  refine Finset.card_le_card_of_injOn (fun c => (c.1, c.2.1, (depthOfSlot c.2.2.1, prefixOfSlot c.2.2.1))) ?_ ?_
  · intro ⟨v, g, sl⟩ hc
    simp only [Finset.mem_coe, activeCols, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc.2 with ⟨i, hi⟩
    simp only [Finset.mem_coe, T, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨v, g, (D.colDepth α v g i, (D.αPerm α i).1 >>> (ϱ - D.colDepth α v g i)), ⟨i, rfl⟩, ?_⟩
    rw [← hi, D.depthOfSlot_colSlotOf, D.prefixOfSlot_colSlotOf]
  · intro ⟨v₁, g₁, sl₁⟩ h₁ ⟨v₂, g₂, sl₂⟩ h₂ hEq
    simp only [Finset.mem_coe, activeCols, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rcases h₁.2 with ⟨i₁, hi₁⟩; rcases h₂.2 with ⟨i₂, hi₂⟩
    have hv : v₁ = v₂ := congrArg Prod.fst hEq
    have hg : g₁ = g₂ := congrArg (fun p => p.2.1) hEq
    have hd : depthOfSlot sl₁.1 = depthOfSlot sl₂.1 := congrArg (fun p => p.2.2.1) hEq
    have hp : prefixOfSlot sl₁.1 = prefixOfSlot sl₂.1 := congrArg (fun p => p.2.2.2) hEq
    have hsl : sl₁ = sl₂ := Fin.ext (by
      rw [← hi₁, ← hi₂] at hd hp ⊢
      rw [D.depthOfSlot_colSlotOf, D.depthOfSlot_colSlotOf] at hd
      rw [D.prefixOfSlot_colSlotOf, D.prefixOfSlot_colSlotOf] at hp
      dsimp only [colSlotOf]; rw [hp, hd])
    exact Prod.ext hv (Prod.ext hg hsl)

private lemma expectation_bound
    (σ : ℝ) (hσ : ((cSubOf Δ * H * 2 ^ μ * B : ℕ) : ℝ) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ)
    (hcolCount :
      let colCount (α : Fin (2 ^ ϱ - 1)) : ℕ :=
        ∑ v : Fin H, ∑ g : Fin (2 ^ (μ - ϱ)),
          (Finset.univ.image fun i : Fin (2 ^ ϱ) =>
            let j := D.colDepth α v g i
            (j, (D.αPerm α i).1 >>> (ϱ - j))).card
      (∑ α : Fin (2 ^ ϱ - 1), (colCount α : ℝ)) / ((2 ^ ϱ - 1 : ℕ) : ℝ) ≤
        ((H * 2 ^ (μ - ϱ) : ℕ) : ℝ) +
        (12 / ((A_param * S_scale * B : ℕ) : ℝ)) *
          ∑ v : Fin H, ∑ x : Fin μ → Bool, (D.loadNat v x : ℝ)) :
    (∑ sub : SubParam ϱ, ((D.Xval : ℝ) - ((2 - lam) / 2) * (D.savedHalf sub : ℝ))) /
      (Fintype.card (SubParam ϱ) : ℝ) ≤
      (1 - (2 - lam) / 32) * (D.Xval : ℝ) + 2 * (D.Tval : ℝ) + D.ZqVal + σ + 2 * D.EextraVal := by
  have hr_pos : 0 < 2 ^ ϱ := Nat.two_pow_pos ϱ
  have hrm1_pos : 0 < 2 ^ ϱ - 1 := by
    have h1 := D.hr_ge; have h2 : 1 ≤ cSubOf Δ := by dsimp only [cSubOf]; omega
    have h3 : 1 ≤ K1Of Δ := by
      dsimp only [K1Of]; have := D.C.hΔ
      have hK : 1 ≤ K_rc (sAct Δ) := by unfold K_rc; have := Nat.one_le_two_pow (n := sAct Δ + 1); omega
      exact Nat.mul_pos this hK
    dsimp only [cSubOf] at h1; omega
  have h2r_pos : (0 : ℝ) < ((2 * 2 ^ ϱ : ℕ) : ℝ) := by positivity
  have hrm1_rpos : (0 : ℝ) < ((2 ^ ϱ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hrm1_pos
  have hcard_sub : (Fintype.card (SubParam ϱ) : ℝ) = ((2 ^ ϱ - 1 : ℕ) : ℝ) * ((2 * 2 ^ ϱ : ℕ) : ℝ) := by
    simp only [SubParam, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    push_cast; ring
  have hcard_pos : (0 : ℝ) < (Fintype.card (SubParam ϱ) : ℝ) := by rw [hcard_sub]; positivity
  -- Step 1: Per-`α` lower bound
  have hper_α : ∀ α : Fin (2 ^ ϱ - 1),
      (1 / 8 : ℝ) * (D.Xval : ℝ) - ((cSubOf Δ * B : ℕ) : ℝ) * ((D.activeCols α).card : ℝ) -
        (D.Tval : ℝ) - D.EextraVal ≤
      (∑ φv : Fin ϱ → Bool, ∑ b₀ : Bool, (D.savedHalf (α, φv, b₀) : ℝ)) / ((2 * 2 ^ ϱ : ℕ) : ℝ) := by
    intro α
    have hTT := D.avg_TT_lower α
    have hGap := D.avg_Gap_upper α
    have hsum_pb := Finset.sum_le_sum fun φv (_ : φv ∈ Finset.univ) =>
      Finset.sum_le_sum fun b₀ (_ : b₀ ∈ Finset.univ) => D.per_sub_saved_lower (α, φv, b₀)
    have hdiv_pb := div_le_div_of_nonneg_right hsum_pb (le_of_lt h2r_pos)
    have hlhs_simp : (∑ φv : Fin ϱ → Bool, ∑ b₀ : Bool,
        ((1 / 2 : ℝ) *
          (((∑ c ∈ D.activeCols α, (2 * D.ttIntCol (α, φv, b₀) c.1 c.2.1 c.2.2.1 +
              (∑ rIdx, D.ttHalfCount (α, φv, b₀) c.1 c.2.1 c.2.2.1 rIdx) * u) : ℕ) : ℝ) -
           ∑ c ∈ D.activeCols α, |∑ i : Fin (2 ^ ϱ),
              (if D.colSlotOf α c.1 c.2.1 i = c.2.2.1 then (D.actWidthAt c.1 c.2.1 i : ℝ) else 0) *
                affineSign ϱ (bitsToNat φv) b₀ i.1|) -
         2 * (K1Of Δ : ℝ) * (B : ℝ) * ((D.activeCols α).card : ℝ) - (D.Tval : ℝ) - D.EextraVal)) /
        ((2 * 2 ^ ϱ : ℕ) : ℝ) =
        (1 / 2 : ℝ) *
          ((∑ φv : Fin ϱ → Bool, ∑ b₀ : Bool,
            ((∑ c ∈ D.activeCols α, (2 * D.ttIntCol (α, φv, b₀) c.1 c.2.1 c.2.2.1 +
              (∑ rIdx, D.ttHalfCount (α, φv, b₀) c.1 c.2.1 c.2.2.1 rIdx) * u) : ℕ) : ℝ)) / ((2 * 2 ^ ϱ : ℕ) : ℝ) -
           (∑ φv : Fin ϱ → Bool, ∑ b₀ : Bool,
            ∑ c ∈ D.activeCols α, |∑ i : Fin (2 ^ ϱ),
              (if D.colSlotOf α c.1 c.2.1 i = c.2.2.1 then (D.actWidthAt c.1 c.2.1 i : ℝ) else 0) *
                affineSign ϱ (bitsToNat φv) b₀ i.1|) / ((2 * 2 ^ ϱ : ℕ) : ℝ)) -
        2 * (K1Of Δ : ℝ) * (B : ℝ) * ((D.activeCols α).card : ℝ) - (D.Tval : ℝ) - D.EextraVal := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      field_simp [ne_of_gt h2r_pos]; push_cast; ring
    have hcsub_cast : ((cSubOf Δ * B : ℕ) : ℝ) = (2 * (K1Of Δ : ℝ) + 1) * (B : ℝ) := by
      dsimp only [cSubOf]; push_cast; ring
    rw [hcsub_cast]; linarith
  -- Step 2: Average over `α` and apply `hcolCount`
  have hdiv_α := div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hper_α α) (le_of_lt hrm1_rpos)
  have hcol_avg : (∑ α : Fin (2 ^ ϱ - 1), ((D.activeCols α).card : ℝ)) / ((2 ^ ϱ - 1 : ℕ) : ℝ) ≤
      ((H * 2 ^ (μ - ϱ) : ℕ) : ℝ) +
      (12 / ((A_param * S_scale * B : ℕ) : ℝ)) * ∑ v : Fin H, ∑ x : Fin μ → Bool, (D.loadNat v x : ℝ) :=
    le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun α _ =>
      Nat.cast_le.mpr (D.activeCols_card_le_colCount α)) (le_of_lt hrm1_rpos)) hcolCount
  have hterm_bound : ((cSubOf Δ * B : ℕ) : ℝ) *
      ((∑ α : Fin (2 ^ ϱ - 1), ((D.activeCols α).card : ℝ)) / ((2 ^ ϱ - 1 : ℕ) : ℝ)) ≤
      σ + (1 / 32 : ℝ) * (2 * (D.Xval : ℝ) + (D.Tval : ℝ) + D.ZqVal + D.EextraVal) := by
    refine le_trans (mul_le_mul_of_nonneg_left hcol_avg (Nat.cast_nonneg _)) ?_
    rw [mul_add]; apply add_le_add
    · have heq_pow : ((cSubOf Δ * B : ℕ) : ℝ) * ((H * 2 ^ (μ - ϱ) : ℕ) : ℝ) =
          ((cSubOf Δ * H * 2 ^ μ * B : ℕ) : ℝ) / ((2 ^ ϱ : ℕ) : ℝ) := by
        have hpow : 2 ^ (μ - ϱ) * 2 ^ ϱ = 2 ^ μ := by rw [← pow_add]; congr 1; have := D.C.hϱμ; omega
        rw [eq_div_iff (ne_of_gt (Nat.cast_pos.mpr hr_pos))]
        have hnat : cSubOf Δ * B * (H * 2 ^ (μ - ϱ)) * 2 ^ ϱ = cSubOf Δ * H * 2 ^ μ * B := by
          calc _ = cSubOf Δ * H * (2 ^ (μ - ϱ) * 2 ^ ϱ) * B := by ring
            _ = cSubOf Δ * H * 2 ^ μ * B := by rw [hpow]
        exact_mod_cast hnat
      rw [heq_pow]; exact hσ
    · have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le D.hu_pos D.huB)
      have hA_pos : (0 : ℝ) < (A_param : ℝ) := Nat.cast_pos.mpr (by have := D.hA_ge; omega)
      have hS_pos : (0 : ℝ) < (S_scale : ℝ) := Nat.cast_pos.mpr D.hS
      have hratio : ((cSubOf Δ * B : ℕ) : ℝ) * (12 / ((A_param * S_scale * B : ℕ) : ℝ)) *
          (∑ v : Fin H, ∑ x : Fin μ → Bool, (D.loadNat v x : ℝ)) =
          (12 * (cSubOf Δ : ℝ) / (A_param : ℝ)) *
          ((∑ v : Fin H, ∑ x : Fin μ → Bool, (D.loadNat v x : ℝ)) / (S_scale : ℝ)) := by
        push_cast; field_simp [ne_of_gt hB_pos, ne_of_gt hA_pos, ne_of_gt hS_pos]
      rw [← mul_assoc, hratio, D.sum_loadNat_div_S]
      have h12 : 12 * (cSubOf Δ : ℝ) / (A_param : ℝ) ≤ 1 / 32 := by
        rw [div_le_div_iff₀ hA_pos (by norm_num : (0 : ℝ) < 32)]
        have hAge := D.hA_ge
        have hnat : 12 * cSubOf Δ * 32 ≤ A_param := by dsimp only [cSubOf]; omega
        have hreal : (12 : ℝ) * (cSubOf Δ : ℝ) * 32 ≤ (A_param : ℝ) := by exact_mod_cast hnat
        linarith
      have hnn : (0 : ℝ) ≤ 2 * (D.Xval : ℝ) + (D.Tval : ℝ) + D.ZqVal + D.EextraVal := by
        have := D.ZqVal_nonneg; have := D.EextraVal_nonneg; positivity
      exact mul_le_mul_of_nonneg_right h12 hnn
  have havg_saved : (1 / 16 : ℝ) * (D.Xval : ℝ) - 2 * (D.Tval : ℝ) - D.ZqVal - σ - 2 * D.EextraVal ≤
      (∑ sub : SubParam ϱ, (D.savedHalf sub : ℝ)) / (Fintype.card (SubParam ϱ) : ℝ) := by
    have hsum_eq : (∑ α : Fin (2 ^ ϱ - 1),
        (∑ φ : Fin ϱ → Bool, ∑ b₀ : Bool, (D.savedHalf (α, φ, b₀) : ℝ)) / ((2 * 2 ^ ϱ : ℕ) : ℝ)) /
        ((2 ^ ϱ - 1 : ℕ) : ℝ) =
        (∑ sub : SubParam ϱ, (D.savedHalf sub : ℝ)) / (Fintype.card (SubParam ϱ) : ℝ) := by
      rw [← Finset.sum_div, div_div, mul_comm ((2 * 2 ^ ϱ : ℕ) : ℝ), ← hcard_sub]
      congr 1; dsimp only [SubParam]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ =>
        (Fintype.sum_prod_type (fun p : (Fin ϱ → Bool) × Bool => (D.savedHalf (α, p) : ℝ))).symm
    have hlhs_α : (∑ α : Fin (2 ^ ϱ - 1),
        ((1 / 8 : ℝ) * (D.Xval : ℝ) - ((cSubOf Δ * B : ℕ) : ℝ) * ((D.activeCols α).card : ℝ) -
          (D.Tval : ℝ) - D.EextraVal)) / ((2 ^ ϱ - 1 : ℕ) : ℝ) =
        (1 / 8 : ℝ) * (D.Xval : ℝ) - ((cSubOf Δ * B : ℕ) : ℝ) *
          ((∑ α : Fin (2 ^ ϱ - 1), ((D.activeCols α).card : ℝ)) / ((2 ^ ϱ - 1 : ℕ) : ℝ)) -
          (D.Tval : ℝ) - D.EextraVal := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hrm1_rpos]
    rw [hlhs_α, hsum_eq] at hdiv_α
    have hT_nn : (0 : ℝ) ≤ (D.Tval : ℝ) := Nat.cast_nonneg _
    have hZ_nn : (0 : ℝ) ≤ D.ZqVal := D.ZqVal_nonneg
    have hE_nn : (0 : ℝ) ≤ D.EextraVal := D.EextraVal_nonneg
    linarith
  have hcoef_pos : (0 : ℝ) < (2 - lam) / 2 := by have := D.hlam_lt; linarith
  have hcoef_le1 : (2 - lam) / 2 ≤ 1 := by have := D.hlam_pos; linarith
  have hrew : (∑ sub : SubParam ϱ, ((D.Xval : ℝ) - ((2 - lam) / 2) * (D.savedHalf sub : ℝ))) /
      (Fintype.card (SubParam ϱ) : ℝ) =
      (D.Xval : ℝ) - ((2 - lam) / 2) *
        ((∑ sub : SubParam ϱ, (D.savedHalf sub : ℝ)) / (Fintype.card (SubParam ϱ) : ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [ne_of_gt hcard_pos]
  rw [hrew]
  have hmul := mul_le_mul_of_nonneg_left havg_saved (le_of_lt hcoef_pos)
  have hpen_nn : (0 : ℝ) ≤ 2 * (D.Tval : ℝ) + D.ZqVal + σ + 2 * D.EextraVal := by
    have hσ_nn : (0 : ℝ) ≤ σ := le_trans (by positivity) hσ
    have hZ_nn := D.ZqVal_nonneg; have hE_nn := D.EextraVal_nonneg
    linarith [Nat.cast_nonneg (α := ℝ) D.Tval]
  nlinarith

private lemma greedyAssign_invariants (sub : SubParam ϱ) {v : Fin H} (hfr : D.C.isFrozen v = false)
    (g : Fin (2 ^ (μ - ϱ))) (sl : ℕ) :
    (∀ rIdx : Fin (K1Of Δ),
      (∑ m ∈ Finset.univ.filter (fun m : Fin A_param => ∃ off, D.greedyAssign sub v g sl m = some (rIdx, off)),
        D.packDem sub v g sl m.1) ≤ S_scale * u * D.ttHalfCount sub v g sl rIdx) ∧
    (∀ rIdx : Fin (K1Of Δ),
      (∑ m ∈ Finset.univ.filter (fun m : Fin A_param => ∃ off, D.greedyAssign sub v g sl m = some (rIdx, off)),
        D.packHalfCount sub v g sl m.1) ≤ D.ttHalfCount sub v g sl rIdx) ∧
    (∀ m rIdx off, D.greedyAssign sub v g sl m = some (rIdx, off) →
      off + D.packHalfCount sub v g sl m.1 ≤ D.ttHalfCount sub v g sl rIdx ∧
      off = ∑ j ∈ Finset.univ.filter (fun j : Fin A_param =>
          j.1 < m.1 ∧ ∃ o, D.greedyAssign sub v g sl j = some (rIdx, o)),
        D.packHalfCount sub v g sl j.1) := by
  have hSu : 0 < S_scale * u := Nat.mul_pos D.hS D.hu_pos
  obtain ⟨hcap, hused, _, hused_le, hoff, _⟩ := greedyLoop_spec (A := A_param) (K₁ := K1Of Δ) hSu
    (fun rIdx => D.ttHalfCount sub v g sl rIdx) (fun m => D.packHalfCount sub v g sl m.1) (fun m => D.packDem sub v g sl m.1)
    (fun m => D.packHalfCount_le_packDem sub hfr g sl m.1)
    (fun m => D.packDem_lt_two_mul_SB sub v g sl m.1)
  refine ⟨fun rIdx => ?_, fun rIdx => ?_, fun m rIdx off hEq => ?_⟩
  · have hc := hcap rIdx
    have hsum_eq : (∑ m ∈ Finset.univ.filter (fun m : Fin A_param => ∃ off, D.greedyAssign sub v g sl m = some (rIdx, off)),
        D.packDem sub v g sl m.1) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin A_param => ∃ off,
          (greedyLoop (S_scale * u) (fun rIdx => D.ttHalfCount sub v g sl rIdx)
            (fun m => D.packHalfCount sub v g sl m.1) (fun m => D.packDem sub v g sl m.1)).2.2.1 m = some (rIdx, off)),
          D.packDem sub v g sl m.1 := by
      refine Finset.sum_congr (Finset.ext fun m => ?_) fun _ _ => rfl
      rw [Finset.mem_filter, Finset.mem_filter]; simp [greedyAssign]
    rw [hsum_eq]; omega
  · have hu := hused rIdx
    have hsum_eq : (∑ m ∈ Finset.univ.filter (fun m : Fin A_param => ∃ off, D.greedyAssign sub v g sl m = some (rIdx, off)),
        D.packHalfCount sub v g sl m.1) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin A_param => ∃ off,
          (greedyLoop (S_scale * u) (fun rIdx => D.ttHalfCount sub v g sl rIdx)
            (fun m => D.packHalfCount sub v g sl m.1) (fun m => D.packDem sub v g sl m.1)).2.2.1 m = some (rIdx, off)),
          D.packHalfCount sub v g sl m.1 := by
      refine Finset.sum_congr (Finset.ext fun m => ?_) fun _ _ => rfl
      rw [Finset.mem_filter, Finset.mem_filter]; simp [greedyAssign]
    rw [hsum_eq, ← hu]; exact hused_le rIdx
  · obtain ⟨hle, heq⟩ := hoff m rIdx off hEq
    refine ⟨le_trans hle (hused_le rIdx), heq.trans ?_⟩
    refine Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, Finset.mem_filter]; simp [greedyAssign]

end SubData

end SimpleOmega94.HalvingSubroundPrep

open SimpleOmega94 in
open SimpleOmega94.HalvingSubroundPrep in
theorem solution
    (lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 2) :
    let xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (y i)
    let natToBits {n : ℕ} (m : ℕ) : Fin n → Bool := fun i => Nat.testBit m i.1
    let ρ_sub : ℝ := 1 - (2 - lam) / 32
    let edgeStep (Δ D_full : ℕ) (isTeth : Bool) : ℕ :=
      if isTeth then 64 * Nat.clog 2 (2 * D_full) else 64 * Nat.clog 2 (2 * Δ)
    let K_rc (sMax : ℕ) : ℕ := sMax + 1 + 2 ^ (sMax + 1)
    let colSlot (j p : ℕ) : ℕ := 2 ^ j - 1 + p
    let depthOfSlot (sl : ℕ) : ℕ := Nat.log 2 (sl + 1)
    let prefixOfSlot (sl : ℕ) : ℕ := sl + 1 - 2 ^ Nat.log 2 (sl + 1)
    let applyRelCode (ϱ sMax j₁ p₁ τ_lo rc : ℕ) : Option (ℕ × ℕ) :=
      if rc ≤ sMax then
        if rc ≤ j₁ then
          some (j₁ - rc, (p₁ ^^^ (τ_lo >>> (ϱ - j₁))) >>> rc)
        else none
      else
        let m := rc - (sMax + 1) + 2
        let d := Nat.log 2 m
        let q := m - 2 ^ d
        if 1 ≤ d ∧ d ≤ sMax ∧ j₁ + d ≤ ϱ then
          let j₂ := j₁ + d
          some (j₂, ((p₁ <<< d) ^^^ q) ^^^ (τ_lo >>> (ϱ - j₂)))
        else none
    let relCodeOf (ϱ sMax j₁ j₂ p₂ τ_lo : ℕ) : ℕ :=
      if j₂ ≤ j₁ then j₁ - j₂
      else
        let d := j₂ - j₁
        let q := (p₂ ^^^ (τ_lo >>> (ϱ - j₂))) % 2 ^ d
        (sMax + 1) + (2 ^ d + q - 2)
    let bitParity : ℕ → ℕ → Bool :=
      Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) fun n ih m =>
        xor (ih m) (Nat.testBit m n)
    let affineColor (ϱ φ : ℕ) (b₀ : Bool) (i : ℕ) : Bool :=
      xor (bitParity ϱ (φ &&& i)) b₀
    ∀ Δ : ℕ, 1 ≤ Δ →
      let s_c : ℕ := 64 * Nat.clog 2 (2 * Δ)
      let K_1 : ℕ := Δ * K_rc s_c
      let A : ℕ := 2 ^ Nat.clog 2 (1024 * (1 + K_1))
      let c_sub : ℕ := 2 * K_1 + 1
      let c_deg : ℕ := 2 * (Δ + 1) ^ 3 * (K_rc s_c) ^ 3
      let c_nabla_sub : ℕ := 512 * (s_c + 10)
      ∀ (H E μ ϱ D_full B u S_scale b_gad : ℕ) (σ : ℝ),
        1 ≤ ϱ → ∀ (hϱμ : ϱ ≤ μ), Δ ≤ D_full → 1 ≤ u → u ≤ B →
        1 ≤ b_gad → (2 * b_gad) ∣ u →
        1 ≤ S_scale → c_sub ≤ 2 ^ ϱ →
        ((c_sub * H * 2 ^ μ * B : ℕ) : ℝ) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ →
        ∀ (isFrozen : Fin H → Bool)
          (src dst : Fin E → Fin H)
          (shift : Fin E → (Fin μ → Bool))
          (width : Fin E → (Fin μ → Bool) → ℕ)
          (loadNat : Fin H → (Fin μ → Bool) → ℕ)
          (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
          (tethInc : Fin H → Fin D_full → Option (Fin E × Bool)),
          let r : ℕ := 2 ^ ϱ
          let μ_out : ℕ := μ - ϱ
          let s_teth : ℕ := 64 * Nat.clog 2 (2 * D_full)
          let isActEdge : Fin E → Bool := fun e => !isFrozen (src e) && !isFrozen (dst e)
          let isTether : Fin E → Bool := fun e => isFrozen (src e) != isFrozen (dst e)
          let highBits (x : Fin μ → Bool) : Fin μ_out → Bool := fun j => x ⟨j.1 + ϱ, Nat.add_lt_of_lt_sub j.2⟩
          let lowBits (x : Fin μ → Bool) : Fin ϱ → Bool := fun j => x ⟨j.1, Nat.lt_of_lt_of_le j.2 hϱμ⟩
          let joinVec (g : Fin μ_out → Bool) (i : Fin ϱ → Bool) : Fin μ → Bool :=
            fun j => if h : j.1 < ϱ then i ⟨j.1, h⟩ else g ⟨j.1 - ϱ, Nat.sub_lt_sub_right (Nat.le_of_not_lt h) j.2⟩
          let xOf (g : Fin (2 ^ μ_out)) (i : Fin r) : Fin μ → Bool :=
            joinVec (natToBits g.1) (natToBits i.1)
          let shiftHi (e : Fin E) : Fin (2 ^ μ_out) :=
            ⟨bitsToNat (highBits (shift e)), bitsToNat_lt _⟩
          let shiftLo (e : Fin E) : Fin r :=
            ⟨bitsToNat (lowBits (shift e)), bitsToNat_lt _⟩
          let outWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x
          let inWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e))
          let X : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => isActEdge e = true),
              ∑ x : Fin μ → Bool, width e x
          let T : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => isTether e = true),
              ∑ x : Fin μ → Bool, width e x
          let Z_q : ℝ :=
            (∑ v ∈ Finset.univ.filter (fun v => isFrozen v = true),
              ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ)
          let E_extra : ℝ :=
            (∑ v ∈ Finset.univ.filter (fun v => isFrozen v = false),
              ∑ x : Fin μ → Bool,
                ((loadNat v x - S_scale * (outWidth v x + inWidth v x) : ℕ) : ℝ)) /
              (S_scale : ℝ)
          let graphDistLe (d : ℕ) (u₀ v₀ : Fin H) : Prop :=
            ∃ (len : ℕ) (walk : Fin (len + 1) → Fin H),
              len ≤ d ∧ walk 0 = u₀ ∧ walk (Fin.last len) = v₀ ∧
              ∀ j : Fin len, ∃ e : Fin E,
                (src e = walk j.castSucc ∧ dst e = walk j.succ) ∨
                (dst e = walk j.castSucc ∧ src e = walk j.succ)
          (∀ e : Fin E, ¬(isFrozen (src e) = true ∧ isFrozen (dst e) = true)) →
          (∀ v : Fin H, isFrozen v = false →
            ∀ (e : Fin E) (isDst : Bool),
              (isActEdge e = true ∧ (if isDst then dst e = v else src e = v)) ↔
                ∃ idx : Fin Δ, actInc v idx = some (e, isDst)) →
          (∀ v idx₁ idx₂ p, actInc v idx₁ = some p → actInc v idx₂ = some p → idx₁ = idx₂) →
          (∀ v : Fin H,
            ∀ (e : Fin E) (isDst : Bool),
              (isTether e = true ∧ (if isDst then dst e = v else src e = v)) ↔
                ∃ idx : Fin D_full, tethInc v idx = some (e, isDst)) →
          (∀ v idx₁ idx₂ p, tethInc v idx₁ = some p → tethInc v idx₂ = some p → idx₁ = idx₂) →
          (∀ e x, isActEdge e = true → u ∣ width e x) →
          (∀ v x, loadNat v x ≤ S_scale * B) →
          (∀ v x, isFrozen v = false →
            S_scale * (outWidth v x + inWidth v x) ≤ loadNat v x) →
          ∀ (αPerm : Fin (r - 1) → Equiv.Perm (Fin r))
            (colDepth : Fin (r - 1) → Fin H → Fin (2 ^ μ_out) → Fin r → ℕ),
            (∀ α (i₁ i₂ : Fin r),
              (αPerm α ⟨i₁.1 ^^^ i₂.1, Nat.xor_lt_two_pow i₁.2 i₂.2⟩).1 =
                (αPerm α i₁).1 ^^^ (αPerm α i₂).1) →
            (∀ α v g i,
              let j := colDepth α v g i
              j ≤ ϱ ∧
              (∑ i' ∈ Finset.univ.filter (fun i' : Fin r =>
                  (αPerm α i').1 >>> (ϱ - j) = (αPerm α i).1 >>> (ϱ - j)),
                loadNat v (xOf g i')) ≤ A * S_scale * B) →
            (∀ α e g i,
              let g' : Fin (2 ^ μ_out) := ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
              let i' : Fin r := ⟨i.1 ^^^ (shiftLo e).1, Nat.xor_lt_two_pow i.2 (shiftLo e).2⟩
              let j₁ := colDepth α (src e) g i
              let j₂ := colDepth α (dst e) g' i'
              j₁ ≤ j₂ + edgeStep Δ D_full (isTether e) ∧
              j₂ ≤ j₁ + edgeStep Δ D_full (isTether e)) →
            (let colCount (α : Fin (r - 1)) : ℕ :=
               ∑ v : Fin H, ∑ g : Fin (2 ^ μ_out),
                 (Finset.univ.image fun i : Fin r =>
                   let j := colDepth α v g i
                   (j, (αPerm α i).1 >>> (ϱ - j))).card
             (∑ α : Fin (r - 1), (colCount α : ℝ)) / ((r - 1 : ℕ) : ℝ) ≤
               ((H * 2 ^ μ_out : ℕ) : ℝ) +
               (12 / ((A * S_scale * B : ℕ) : ℝ)) *
                 ∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) →
            let SubParam := Fin (r - 1) × (Fin ϱ → Bool) × Bool
            let isZeroAct (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : Bool :=
              !isFrozen v && decide (outWidth v (xOf g i) + inWidth v (xOf g i) = 0)
            let colSlotOf (α : Fin (r - 1)) (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              let j := colDepth α v g i
              colSlot j ((αPerm α i).1 >>> (ϱ - j))
            let thinPref (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              ∑ i' ∈ Finset.univ.filter (fun i' : Fin r =>
                  isZeroAct v g i' = false ∧
                  affineColor ϱ φ b₀ i'.1 = false ∧
                  colSlotOf α v g i' = colSlotOf α v g i ∧
                  (αPerm α i').1 < (αPerm α i).1),
                loadNat v (xOf g i')
            let packIdx (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              thinPref sub v g i / (S_scale * B)
            let packDem (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl m : ℕ) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              ∑ i ∈ Finset.univ.filter (fun i : Fin r =>
                  isZeroAct v g i = false ∧
                  affineColor ϱ φ b₀ i.1 = false ∧
                  colSlotOf α v g i = sl ∧
                  packIdx sub v g i = m),
                loadNat v (xOf g i)
            let edgeWidthAt (e : Fin E) (isDst : Bool) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              if isDst then width e (xorVec (xOf g i) (shift e)) else width e (xOf g i)
            let actWidthAt (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              ∑ aIdx : Fin Δ,
                Option.elim (actInc v aIdx) 0 (fun p => edgeWidthAt p.1 p.2 g i)
            let packHalfCount (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl m : ℕ) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              ∑ i ∈ Finset.univ.filter (fun i : Fin r =>
                  isZeroAct v g i = false ∧
                  affineColor ϱ φ b₀ i.1 = false ∧
                  colSlotOf α v g i = sl ∧
                  packIdx sub v g i = m),
                (actWidthAt v g i / u)
            let ttHalfCount (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl : ℕ)
                (rIdx : Fin K_1) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              let aIdx : Fin Δ := ⟨rIdx.1 / K_rc s_c, Nat.div_lt_of_lt_mul (by
                have h := rIdx.2; dsimp only [K_1] at h; rw [Nat.mul_comm]; exact h)⟩
              let rc : ℕ := rIdx.1 % K_rc s_c
              Option.elim (actInc v aIdx) 0 fun p =>
                let e := p.1; let isDst := p.2
                if bitParity ϱ (φ &&& (shiftLo e).1) = true then 0
                else
                  let v' := if isDst then src e else dst e
                  let g' : Fin (2 ^ μ_out) :=
                    ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
                  Option.elim
                    (applyRelCode ϱ s_c (depthOfSlot sl) (prefixOfSlot sl)
                      (αPerm α (shiftLo e)).1 rc)
                    0 fun jp =>
                      let sl' := colSlot jp.1 jp.2
                      if v' = v ∧ g' = g ∧ sl' = sl then 0
                      else
                        ∑ i ∈ Finset.univ.filter (fun i : Fin r =>
                            isZeroAct v g i = false ∧
                            affineColor ϱ φ b₀ i.1 = true ∧
                            colSlotOf α v g i = sl ∧
                            let i' : Fin r := ⟨i.1 ^^^ (shiftLo e).1, Nat.xor_lt_two_pow i.2 (shiftLo e).2⟩
                            colSlotOf α v' g' i' = sl' ∧
                            relCodeOf ϱ s_c (colDepth α v g i) (colDepth α v' g' i')
                              ((αPerm α i').1 >>> (ϱ - colDepth α v' g' i'))
                              (αPerm α (shiftLo e)).1 = rc),
                          (edgeWidthAt e isDst g i / u)
            let greedyAssign (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl : ℕ) :
                Fin A → Option (Fin K_1 × ℕ) :=
              (Fin.foldl A
                (fun (st : (Fin K_1 → ℕ) × (Fin K_1 → ℕ) × (Fin A → Option (Fin K_1 × ℕ)) × Bool)
                    (m : Fin A) =>
                  let remCap := st.1
                  let usedH := st.2.1
                  let asgn := st.2.2.1
                  let stopped := st.2.2.2
                  let km := packHalfCount sub v g sl m.1
                  let dm := packDem sub v g sl m.1
                  if stopped || decide (km = 0) then st
                  else
                    Option.elim
                      ((List.finRange K_1).find? (fun rIdx => decide (dm ≤ remCap rIdx)))
                      (remCap, usedH, asgn, true)
                      fun rIdx =>
                        (fun r' => if r' = rIdx then remCap r' - dm else remCap r',
                         fun r' => if r' = rIdx then usedH r' + km else usedH r',
                         fun m' => if m' = m then some (rIdx, usedH rIdx) else asgn m',
                         false))
                (fun rIdx => S_scale * u * ttHalfCount sub v g sl rIdx,
                 fun _ => 0,
                 fun _ => none,
                 false)).2.2.1
            let numPairsCol (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl : ℕ) : ℕ :=
              if isFrozen v then 0
              else ∑ m : Fin A,
                if (greedyAssign sub v g sl m).isSome then packHalfCount sub v g sl m.1 else 0
            let numPairs (sub : SubParam) : ℕ :=
              ∑ v : Fin H, ∑ g : Fin (2 ^ μ_out), ∑ sl : Fin (2 * r), numPairsCol sub v g sl.1
            let ttIntHalf (sub : SubParam) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              ∑ e ∈ Finset.univ.filter (fun e => isActEdge e = true ∧ src e = dst e ∧
                  (shiftHi e).1 = 0 ∧ bitParity ϱ (φ &&& (shiftLo e).1) = false),
                ∑ g : Fin (2 ^ μ_out), ∑ i : Fin r,
                  let i' : Fin r := ⟨i.1 ^^^ (shiftLo e).1, Nat.xor_lt_two_pow i.2 (shiftLo e).2⟩
                  if affineColor ϱ φ b₀ i.1 = true ∧
                     colSlotOf α (src e) g i = colSlotOf α (src e) g i' then
                    width e (xOf g i)
                  else 0
            let savedHalf (sub : SubParam) : ℕ :=
              ttIntHalf sub + numPairs sub * u
            let originPos (v' : Fin (3 * r * H)) : Fin H :=
              ⟨v'.1 / (3 * r), Nat.div_lt_of_lt_mul v'.2⟩
            let isFrozen_out (v' : Fin (3 * r * H)) : Bool := isFrozen (originPos v')
            let mkHostPos (v : Fin H) (sl : ℕ) : Fin (3 * r * H) :=
              ⟨v.1 * (3 * r) + min sl (3 * r - 1), by
                have hr : 0 < 3 * r := Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)
                have hmin : min sl (3 * r - 1) < 3 * r :=
                  Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hr Nat.zero_lt_one)
                have h1 : v.1 * (3 * r) + min sl (3 * r - 1) < (v.1 + 1) * (3 * r) :=
                  Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hmin (v.1 * (3 * r))) (Nat.add_one_mul v.1 (3 * r)).symm
                have h2 : (v.1 + 1) * (3 * r) ≤ H * (3 * r) := Nat.mul_le_mul_right _ v.2
                exact Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le h1 h2) (Nat.mul_comm H (3 * r))⟩
            let stepAct1 (α : Fin (r - 1)) (st : Fin H × ℕ × (Fin μ_out → Bool))
                (optA : Option (Fin Δ)) (rc : Fin (K_rc s_c)) :
                Option (Fin H × ℕ × (Fin μ_out → Bool)) :=
              let v := st.1; let sl := st.2.1; let sh := st.2.2
              if isFrozen v = true ∨ !(sl < 2 * r - 1) then none
              else Option.elim optA
                (if rc.1 = 0 then some (v, sl, sh) else none)
                fun aIdx =>
                  Option.elim (actInc v aIdx) none fun p =>
                    let e := p.1; let isDst := p.2
                    let v' := if isDst then src e else dst e
                    Option.elim
                      (applyRelCode ϱ s_c (depthOfSlot sl) (prefixOfSlot sl)
                        (αPerm α (shiftLo e)).1 rc.1)
                      none fun jp =>
                        if jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1 then
                          some (v', colSlot jp.1 jp.2, xorVec sh (highBits (shift e)))
                        else none
            let stepTeth1 (α : Fin (r - 1)) (v_f : Fin H) (sl_f : ℕ)
                (tIdx : Fin D_full) (rc_t : Fin (K_rc s_teth)) :
                Option (Fin H × ℕ × (Fin μ_out → Bool)) :=
              if isFrozen v_f = false ∨ !(sl_f < 2 * r - 1) then none
              else Option.elim (tethInc v_f tIdx) none fun p =>
                let e := p.1; let isDst := p.2
                let v_a0 := if isDst then src e else dst e
                Option.elim
                  (applyRelCode ϱ s_teth (depthOfSlot sl_f) (prefixOfSlot sl_f)
                    (αPerm α (shiftLo e)).1 rc_t.1)
                  none fun jp =>
                    if jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1 then
                      some (v_a0, colSlot jp.1 jp.2, highBits (shift e))
                    else none
            ∃ (E_out : Fin (r - 1) → ℕ) (D_full_out : ℕ)
              (src_out dst_out : ∀ α, Fin (E_out α) → Fin (3 * r * H))
              (shift_out : ∀ α, Fin (E_out α) → (Fin μ_out → Bool)),
              let isActEdge_out (α : Fin (r - 1)) (e' : Fin (E_out α)) : Bool :=
                !isFrozen_out (src_out α e') && !isFrozen_out (dst_out α e')
              Nat.log 2 (2 * D_full_out) ≤ c_nabla_sub * Nat.log 2 (2 * D_full) ∧
              (∀ α,
                (∀ e', ¬(isFrozen_out (src_out α e') = true ∧ isFrozen_out (dst_out α e') = true)) ∧
                (∀ v', isFrozen_out v' = false →
                  (Finset.univ.filter (fun e' => isActEdge_out α e' = true ∧ src_out α e' = v')).card +
                  (Finset.univ.filter (fun e' => isActEdge_out α e' = true ∧ dst_out α e' = v')).card ≤ c_deg) ∧
                (∀ v',
                  (Finset.univ.filter (fun e' => src_out α e' = v')).card +
                  (Finset.univ.filter (fun e' => dst_out α e' = v')).card ≤ D_full_out) ∧
                (∀ e', graphDistLe 3 (originPos (src_out α e')) (originPos (dst_out α e'))) ∧
                (∀ (v₀ : Fin H) (sl₀ : ℕ) (st1 st2 st3 : Fin H × ℕ × (Fin μ_out → Bool))
                   (oa1 oa2 oa3 : Option (Fin Δ)) (rc1 rc2 rc3 : Fin (K_rc s_c)),
                  stepAct1 α (v₀, sl₀, fun _ => false) oa1 rc1 = some st1 →
                  stepAct1 α st1 oa2 rc2 = some st2 →
                  stepAct1 α st2 oa3 rc3 = some st3 →
                  ∃ e' : Fin (E_out α),
                    src_out α e' = mkHostPos v₀ sl₀ ∧
                    dst_out α e' = mkHostPos st3.1 st3.2.1 ∧
                    shift_out α e' = st3.2.2) ∧
                (∀ (v_f : Fin H) (sl_f : ℕ) (st1 st2 : Fin H × ℕ × (Fin μ_out → Bool))
                   (tIdx : Fin D_full) (rc_t : Fin (K_rc s_teth))
                   (oa : Option (Fin Δ)) (rc_a : Fin (K_rc s_c)),
                  stepTeth1 α v_f sl_f tIdx rc_t = some st1 →
                  stepAct1 α st1 oa rc_a = some st2 →
                  ∃ e' : Fin (E_out α),
                    src_out α e' = mkHostPos v_f sl_f ∧
                    dst_out α e' = mkHostPos st2.1 st2.2.1 ∧
                    shift_out α e' = st2.2.2)) ∧
              (∀ sub v g i, isFrozen v = false → isZeroAct v g i = false → packIdx sub v g i < A) ∧
              (∀ sub v g sl, isFrozen v = false →
                (∀ rIdx : Fin K_1,
                  (∑ m ∈ Finset.univ.filter (fun m : Fin A => ∃ off, greedyAssign sub v g sl m = some (rIdx, off)),
                    packDem sub v g sl m.1) ≤ S_scale * u * ttHalfCount sub v g sl rIdx) ∧
                (∀ rIdx : Fin K_1,
                  (∑ m ∈ Finset.univ.filter (fun m : Fin A => ∃ off, greedyAssign sub v g sl m = some (rIdx, off)),
                    packHalfCount sub v g sl m.1) ≤ ttHalfCount sub v g sl rIdx) ∧
                (∀ m rIdx off, greedyAssign sub v g sl m = some (rIdx, off) →
                  off + packHalfCount sub v g sl m.1 ≤ ttHalfCount sub v g sl rIdx ∧
                  off = ∑ j ∈ Finset.univ.filter (fun j : Fin A =>
                      j.1 < m.1 ∧ ∃ o, greedyAssign sub v g sl j = some (rIdx, o)),
                    packHalfCount sub v g sl j.1)) ∧
              ((∑ sub : SubParam, ((X : ℝ) - ((2 - lam) / 2) * (savedHalf sub : ℝ))) /
                (Fintype.card SubParam : ℝ) ≤
                ρ_sub * (X : ℝ) + 2 * (T : ℝ) + Z_q + σ + 2 * E_extra) := by
  intro xorVec natToBits ρ_sub edgeStep K_rc colSlot depthOfSlot prefixOfSlot
    applyRelCode relCodeOf bitParity affineColor
    Δ hΔ s_c K_1 A c_sub c_deg c_nabla_sub
    H E μ ϱ D_full B u S_scale b_gad σ
    hϱ hϱμ hΔD hu_pos huB hb_gad hb_dvd hS hr_ge hσ
    isFrozen src dst shift width loadNat actInc tethInc
    r μ_out s_teth isActEdge isTether highBits lowBits joinVec xOf shiftHi shiftLo
    outWidth inWidth X T Z_q E_extra graphDistLe
    hnoFF hactInc_iff hactInc_inj htethInc_iff htethInc_inj hact_dvd hload_le hload_ge
    αPerm colDepth hα_lin hcolLoad hcolStep hcolCount
  have hA_ge : 1024 * (1 + K1Of Δ) ≤ A := Nat.le_pow_clog (by omega) _
  clear_value A
  intro SubParam isZeroAct colSlotOf thinPref packIdx packDem edgeWidthAt actWidthAt
    packHalfCount ttHalfCount greedyAssign numPairsCol numPairs ttIntHalf savedHalf
    originPos isFrozen_out mkHostPos stepAct1 stepTeth1
  let C : SubCtx H E μ ϱ Δ D_full :=
    { hϱ := hϱ, hϱμ := hϱμ, hΔ := hΔ, hΔD := hΔD,
      isFrozen := isFrozen, src := src, dst := dst, shift := shift,
      actInc := actInc, tethInc := tethInc, hnoFF := hnoFF,
      hactInc_iff := hactInc_iff, hactInc_inj := hactInc_inj,
      htethInc_iff := htethInc_iff, htethInc_inj := htethInc_inj }
  let D : SubData H E μ ϱ Δ D_full B u S_scale b_gad 1 A lam :=
    { C := C, hA_ge := hA_ge, hb_gad := hb_gad, hlam_pos := hlam_pos, hlam_lt := hlam_lt,
      hnumGad := le_refl 1, bundles := fun _ _ => 0,
      hbundles_sum := fun _ => by simp; positivity,
      hu_pos := hu_pos, huB := huB, hb_dvd := hb_dvd, hS := hS, hr_ge := hr_ge,
      width := width, loadNat := loadNat, hact_dvd := hact_dvd,
      hload_le := hload_le, hload_ge := hload_ge,
      αPerm := αPerm, colDepth := colDepth, hα_lin := hα_lin,
      hcolLoad := hcolLoad, hcolStep := hcolStep }
  have hActW : actWidthAt = D.actWidthAt := by
    funext v g i
    dsimp only [actWidthAt, SubData.actWidthAt]
    refine Finset.sum_congr rfl fun aIdx _ => ?_
    have h1 : D.C.actInc v aIdx = actInc v aIdx := rfl
    rw [h1]; cases actInc v aIdx <;> rfl
  have hPackH : packHalfCount = D.packHalfCount := by
    funext sub v g sl m
    dsimp only [packHalfCount, SubData.packHalfCount]
    rw [hActW]; rfl
  have hTT : ttHalfCount = D.ttHalfCount := by
    funext sub v g sl rIdx
    dsimp only [ttHalfCount, SubData.ttHalfCount]
    have h1 : D.C.actInc v ⟨@Fin.val (K1Of Δ) rIdx / HalvingSubroundPrep.K_rc (sAct Δ),
          Nat.div_lt_of_lt_mul (by
            have h := rIdx.2; dsimp only [K_1] at h; rw [Nat.mul_comm]; exact h)⟩ =
        actInc v ⟨rIdx.1 / K_rc s_c, Nat.div_lt_of_lt_mul (by
          have h := rIdx.2; dsimp only [K_1] at h; rw [Nat.mul_comm]; exact h)⟩ := rfl
    rw [h1]
    cases actInc v ⟨rIdx.1 / K_rc s_c, Nat.div_lt_of_lt_mul (by
          have h := rIdx.2; dsimp only [K_1] at h; rw [Nat.mul_comm]; exact h)⟩ with
    | none => rfl
    | some p =>
      dsimp only
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      have h2 : HalvingSubroundPrep.applyRelCode ϱ (sAct Δ) (HalvingSubroundPrep.depthOfSlot sl)
            (HalvingSubroundPrep.prefixOfSlot sl) (D.αPerm sub.1 (D.C.shiftLo p.1)).1
            (@Fin.val (K1Of Δ) rIdx % HalvingSubroundPrep.K_rc (sAct Δ)) =
          applyRelCode ϱ s_c (depthOfSlot sl) (prefixOfSlot sl) (αPerm sub.1 (shiftLo p.1)).1
            (rIdx.1 % K_rc s_c) := rfl
      rw [h2]
      cases applyRelCode ϱ s_c (depthOfSlot sl) (prefixOfSlot sl) (αPerm sub.1 (shiftLo p.1)).1
          (rIdx.1 % K_rc s_c) <;> rfl
  have hGr : greedyAssign = D.greedyAssign := by
    funext sub v g sl
    dsimp only [greedyAssign, SubData.greedyAssign, greedyLoop]
    refine congrArg
      (fun (x : (Fin K_1 → ℕ) × (Fin K_1 → ℕ) × (Fin A → Option (Fin K_1 × ℕ)) × Bool) => x.2.2.1)
      (congr (congrArg (Fin.foldl A) ?_) ?_)
    · funext st m
      rw [hPackH]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      have hdm : D.packDem = packDem := rfl
      rw [hdm]
      dsimp only [K1Of, sAct, HalvingSubroundPrep.K_rc, K_1, s_c, K_rc] at st ⊢
      cases (List.finRange _).find? (fun rIdx => decide (packDem sub v g sl m.1 ≤ st.1 rIdx)) <;> rfl
    · refine Prod.ext (funext fun rIdx => by rw [hTT]) rfl
  have hSaved : savedHalf = D.savedHalf := by
    funext sub
    dsimp only [savedHalf, SubData.savedHalf, numPairs, SubData.numPairs,
      numPairsCol, SubData.numPairsCol]
    rw [hGr, hPackH]; rfl
  have hStepA : stepAct1 = fun α => C.stepAct1 (αPerm α) := by
    funext α st optA rc
    dsimp only [stepAct1, SubCtx.stepAct1]
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    cases optA with
    | none => rfl
    | some aIdx =>
      dsimp only [Option.elim]
      have h1 : C.actInc st.1 aIdx = actInc st.1 aIdx := rfl
      rw [h1]; cases actInc st.1 aIdx with
      | none => rfl
      | some p =>
        dsimp only [Option.elim]
        have h2 : HalvingSubroundPrep.applyRelCode ϱ (sAct Δ) (HalvingSubroundPrep.depthOfSlot st.2.1)
              (HalvingSubroundPrep.prefixOfSlot st.2.1) (αPerm α (C.shiftLo p.1)).1
              (@Fin.val (HalvingSubroundPrep.K_rc (sAct Δ)) rc) =
            applyRelCode ϱ s_c (depthOfSlot st.2.1) (prefixOfSlot st.2.1)
              (αPerm α (shiftLo p.1)).1 rc.1 := rfl
        rw [h2]; cases applyRelCode ϱ s_c (depthOfSlot st.2.1) (prefixOfSlot st.2.1)
            (αPerm α (shiftLo p.1)).1 rc.1 <;> rfl
  have hStepT : stepTeth1 = fun α => C.stepTeth1 (αPerm α) := by
    funext α v_f sl_f tIdx rc_t
    dsimp only [stepTeth1, SubCtx.stepTeth1]
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    have h1 : C.tethInc v_f tIdx = tethInc v_f tIdx := rfl
    rw [h1]; cases tethInc v_f tIdx with
    | none => rfl
    | some p =>
      dsimp only [Option.elim]
      have h2 : HalvingSubroundPrep.applyRelCode ϱ (sTeth D_full) (HalvingSubroundPrep.depthOfSlot sl_f)
            (HalvingSubroundPrep.prefixOfSlot sl_f) (αPerm α (C.shiftLo p.1)).1
            (@Fin.val (HalvingSubroundPrep.K_rc (sTeth D_full)) rc_t) =
          applyRelCode ϱ s_teth (depthOfSlot sl_f) (prefixOfSlot sl_f)
            (αPerm α (shiftLo p.1)).1 rc_t.1 := rfl
      rw [h2]; cases applyRelCode ϱ s_teth (depthOfSlot sl_f) (prefixOfSlot sl_f)
          (αPerm α (shiftLo p.1)).1 rc_t.1 <;> rfl
  refine ⟨fun α => C.E_out (αPerm α),
    c_deg + D_full * K_rc s_teth * (Δ + 1) * K_rc s_c,
    fun α => C.src_out (αPerm α),
    fun α => C.dst_out (αPerm α),
    fun α => C.shift_out (αPerm α),
    log2_two_mul_D_full_out_le hΔ hΔD,
    fun α => ?_,
    fun sub v g i hfr hnz => D.packIdx_lt_A_of_act sub hfr g i hnz,
    fun sub v g sl hfr => by
      rw [hGr, hTT, hPackH]
      exact D.greedyAssign_invariants sub hfr g sl,
    by rw [hSaved]; exact D.expectation_bound σ hσ hcolCount⟩
  obtain ⟨h1, h2, h3, h4⟩ := C.hostGraph_bounds (αPerm α)
  refine ⟨h1, h2, h3, h4,
    fun v₀ sl₀ st1 st2 st3 oa1 oa2 oa3 rc1 rc2 rc3 hs1 hs2 hs3 => by
      rw [hStepA] at hs1 hs2 hs3
      exact C.exists_actHostEdge (αPerm α) hs1 hs2 hs3,
    fun v_f sl_f st1 st2 tIdx rc_t oa rc_a hs1 hs2 => by
      rw [hStepT] at hs1; rw [hStepA] at hs2
      exact C.exists_tethHostEdge (αPerm α) hs1 hs2⟩
