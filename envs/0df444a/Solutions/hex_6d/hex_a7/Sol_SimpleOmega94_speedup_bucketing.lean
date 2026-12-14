-- Prove2me | solution 1 for SimpleOmega94.speedup_bucketing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T15:05:29.266654+00:00
-- url     : https://prove2.me/submissions/7894d96c-2272-48de-bb61-2a915095f508

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_f1.hex_e7.Thm_SimpleOmega94_trace_network_circuit
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.SpeedupBucketing

/-! ## Section 1: Bit-vector split/merge and `Nat.testBit` helpers -/

private def xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (y i)

private def natToBits (n m : ℕ) : Fin n → Bool :=
  fun i => Nat.testBit m i.1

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
          rw [hpow]; omega
      rw [hmod2, ← testBit_eq_mod_two]
      have hprev := ih (fun j => x j.castSucc) ⟨i.1, hi⟩
      simpa [natToBits, hlow_eq] using hprev
    · have hilast : i = Fin.last n := by ext; simp; omega
      subst hilast
      simp only [Fin.val_last, testBit_eq_mod_two]
      cases hlast : x (Fin.last n)
      · simp only [Bool.false_eq_true, ite_false, add_zero]
        rw [Nat.div_eq_of_lt hlow_lt]; rfl
      · simp only [ite_true]
        rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlow_lt]; rfl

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
    have hlow : ∀ j : Fin n, Nat.testBit m j.1 = Nat.testBit m0 j.1 := fun j => by
      rw [Nat.testBit_mod_two_pow]; simp [j.2]
    have hsum_low :
        (∑ j : Fin n, if Nat.testBit m (j.castSucc : Fin (n + 1)).1 then
          2 ^ (j.castSucc : Fin (n + 1)).1 else 0) = m0 := by
      have := ih (Nat.mod_lt m (by positivity : 0 < 2 ^ n))
      simpa [bitsToNat, natToBits, hlow] using this
    rw [hsum_low]
    simp only [Fin.val_last, testBit_eq_mod_two]
    change m0 + (if decide (m1 % 2 = 1) then 2 ^ n else 0) = m
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1_le with h0 | h1
    · simp [h0] at hm_split ⊢; exact hm_split
    · simp [h1] at hm_split ⊢; omega

private def splitLo {ν s_exp : ℕ} (hs : s_exp ≤ ν) (x : Fin ν → Bool) : Fin s_exp → Bool :=
  fun j => x ⟨j.1, by omega⟩

private def splitHi {ν s_exp : ℕ} (x : Fin ν → Bool) : Fin (ν - s_exp) → Bool :=
  fun j => x ⟨s_exp + j.1, by omega⟩

private def mergeBits {ν s_exp : ℕ} (hs : s_exp ≤ ν)
    (y : Fin s_exp → Bool) (x_hi : Fin (ν - s_exp) → Bool) : Fin ν → Bool :=
  fun j => if h : j.1 < s_exp then y ⟨j.1, h⟩ else x_hi ⟨j.1 - s_exp, by omega⟩

private lemma splitLo_mergeBits {ν s_exp : ℕ} (hs : s_exp ≤ ν)
    (y : Fin s_exp → Bool) (x_hi : Fin (ν - s_exp) → Bool) :
    splitLo hs (mergeBits hs y x_hi) = y := by
  funext j; simp [splitLo, mergeBits, j.2]

private lemma splitHi_mergeBits {ν s_exp : ℕ} (hs : s_exp ≤ ν)
    (y : Fin s_exp → Bool) (x_hi : Fin (ν - s_exp) → Bool) :
    splitHi (mergeBits hs y x_hi) = x_hi := by
  funext j
  have h1 : ¬ (s_exp + j.1 < s_exp) := by omega
  simp [splitHi, mergeBits, h1]

private lemma mergeBits_split {ν s_exp : ℕ} (hs : s_exp ≤ ν) (x : Fin ν → Bool) :
    mergeBits hs (splitLo hs x) (splitHi x) = x := by
  funext j
  unfold mergeBits splitLo splitHi
  split_ifs with h
  · rfl
  · congr 1; ext; simp; omega

private lemma mergeBits_xorVec {ν s_exp : ℕ} (hs : s_exp ≤ ν)
    (y₁ y₂ : Fin s_exp → Bool) (x₁ x₂ : Fin (ν - s_exp) → Bool) :
    xorVec (mergeBits hs y₁ x₁) (mergeBits hs y₂ x₂) =
      mergeBits hs (xorVec y₁ y₂) (xorVec x₁ x₂) := by
  funext j
  unfold xorVec mergeBits
  split_ifs <;> rfl

private lemma bitsToNat_mergeBits {ν s_exp : ℕ} (hs : s_exp ≤ ν)
    (y : Fin s_exp → Bool) (x_hi : Fin (ν - s_exp) → Bool) :
    bitsToNat (mergeBits hs y x_hi) = bitsToNat x_hi * 2 ^ s_exp + bitsToNat y := by
  unfold bitsToNat
  have hsum : ∀ (f : Fin ν → ℕ),
      ∑ j : Fin ν, f j =
        (∑ j : Fin s_exp, f ⟨j.1, by omega⟩) +
        (∑ j : Fin (ν - s_exp), f ⟨s_exp + j.1, by omega⟩) := by
    intro f
    let e : Fin s_exp ⊕ Fin (ν - s_exp) ≃ Fin ν :=
      { toFun := Sum.elim (fun j => ⟨j.1, by omega⟩) (fun j => ⟨s_exp + j.1, by omega⟩)
        invFun := fun j => if h : j.1 < s_exp then Sum.inl ⟨j.1, h⟩ else Sum.inr ⟨j.1 - s_exp, by omega⟩
        left_inv := fun s => by
          rcases s with j | j
          · simp [j.2]
          · have : ¬ (s_exp + j.1 < s_exp) := by omega
            simp [this]
        right_inv := fun j => by
          dsimp only
          split_ifs with h
          · rfl
          · ext; simp; omega }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; rfl
  rw [hsum]
  have h1 : (∑ j : Fin s_exp, if mergeBits hs y x_hi ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) =
      ∑ j : Fin s_exp, if y j then 2 ^ j.1 else 0 :=
    Finset.sum_congr rfl fun j _ => by simp [mergeBits, j.2]
  have h2 : (∑ j : Fin (ν - s_exp),
        if mergeBits hs y x_hi ⟨s_exp + j.1, by omega⟩ then 2 ^ (s_exp + j.1) else 0) =
      (∑ j : Fin (ν - s_exp), if x_hi j then 2 ^ j.1 else 0) * 2 ^ s_exp := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnot : ¬ (s_exp + j.1 < s_exp) := by omega
    simp only [mergeBits, hnot, dite_false, Nat.add_sub_cancel_left]
    split_ifs <;> simp [pow_add, mul_comm]
  rw [h1, h2, add_comm]

/-! ## Section 2: Binary-tree heap subtree predicate and host graph -/

private def inSubtree (K h m : ℕ) : Bool :=
  decide ((2 ^ K + m) / 2 ^ (K - Nat.log 2 h) = h)

private lemma nat_log2_two_mul {h : ℕ} (hh : 1 ≤ h) :
    Nat.log 2 (2 * h) = Nat.log 2 h + 1 := by
  rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]

private lemma nat_log2_two_mul_add_one {h : ℕ} (hh : 1 ≤ h) :
    Nat.log 2 (2 * h + 1) = Nat.log 2 h + 1 := by
  apply le_antisymm
  · apply Nat.lt_succ_iff.mp
    rw [Nat.log_lt_iff_lt_pow (by omega) (by omega)]
    have hlt : h < 2 ^ (Nat.log 2 h + 1) := Nat.lt_pow_succ_log_self (by omega) h
    have : 2 ^ (Nat.log 2 h + 1 + 1) = 2 * 2 ^ (Nat.log 2 h + 1) := by rw [pow_succ, mul_comm]
    omega
  · exact le_trans (by rw [nat_log2_two_mul hh]) (Nat.log_mono_right (by omega))

private lemma nat_log2_lt_of_lt_pow {K h : ℕ} (hh1 : 1 ≤ h) (hh : h < 2 ^ K) :
    Nat.log 2 h < K :=
  (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hh

private lemma nat_log2_leaf {K m : ℕ} (hm : m < 2 ^ K) :
    Nat.log 2 (2 ^ K + m) = K := by
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by positivity)).mpr
      (by rw [pow_succ, mul_two]; omega))
  · exact (Nat.le_log_iff_pow_le (by omega) (by positivity)).mpr (by omega)

private lemma inSubtree_root (K m : ℕ) (hm : m < 2 ^ K) :
    inSubtree K 1 m = true := by
  unfold inSubtree
  simp only [Nat.log_one_right, Nat.sub_zero, decide_eq_true_eq]
  rw [Nat.add_div_left _ (by positivity : 0 < 2 ^ K)]
  have : m / 2 ^ K = 0 := Nat.div_eq_of_lt hm
  omega

private lemma inSubtree_leaf {K m m' : ℕ} (hm' : m' < 2 ^ K) :
    inSubtree K (2 ^ K + m') m = decide (m = m') := by
  unfold inSubtree
  rw [nat_log2_leaf hm', Nat.sub_self, pow_zero, Nat.div_one]
  by_cases h : m = m' <;> simp [h]

private lemma inSubtree_children {K h m : ℕ} (hh1 : 1 ≤ h) (hhP : h < 2 ^ K) :
    (inSubtree K (2 * h) m = true → inSubtree K h m = true) ∧
    (inSubtree K (2 * h + 1) m = true → inSubtree K h m = true) ∧
    ¬ (inSubtree K (2 * h) m = true ∧ inSubtree K (2 * h + 1) m = true) ∧
    (inSubtree K h m = true →
      inSubtree K (2 * h) m = true ∨ inSubtree K (2 * h + 1) m = true) := by
  have hlog_lt : Nat.log 2 h < K := nat_log2_lt_of_lt_pow hh1 hhP
  have hL : Nat.log 2 (2 * h) = Nat.log 2 h + 1 := nat_log2_two_mul hh1
  have hR : Nat.log 2 (2 * h + 1) = Nat.log 2 h + 1 := nat_log2_two_mul_add_one hh1
  have hsub : K - Nat.log 2 h = (K - (Nat.log 2 h + 1)) + 1 := by omega
  have hdiv2 : (2 ^ K + m) / 2 ^ (K - Nat.log 2 h) =
      ((2 ^ K + m) / 2 ^ (K - (Nat.log 2 h + 1))) / 2 := by
    rw [hsub, pow_succ, Nat.div_div_eq_div_mul]
  unfold inSubtree
  rw [hL, hR]
  set q := (2 ^ K + m) / 2 ^ (K - (Nat.log 2 h + 1))
  rw [hdiv2]
  simp only [decide_eq_true_eq]
  exact ⟨fun hq => by omega, fun hq => by omega, fun ⟨h1, h2⟩ => by omega, fun hq => by omega⟩

private def KTree (μ : ℕ) : ℕ := max 1 (Nat.clog 2 (2 * μ + 1))
private def PTree (μ : ℕ) : ℕ := 2 ^ KTree μ
private def HTree (μ : ℕ) : ℕ := 2 * PTree μ - 1
private def ETree (μ : ℕ) : ℕ := 3 * PTree μ - 2

private lemma PTree_ge_two (μ : ℕ) : 2 ≤ PTree μ := by
  unfold PTree KTree
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ max 1 (Nat.clog 2 (2 * μ + 1)) := Nat.pow_le_pow_right (by omega) (le_max_left _ _)

private lemma two_mul_lt_PTree (μ : ℕ) : 2 * μ < PTree μ := by
  unfold PTree KTree
  have h1 : 2 * μ + 1 ≤ 2 ^ Nat.clog 2 (2 * μ + 1) := Nat.le_pow_clog (by omega) _
  have h2 : 2 ^ Nat.clog 2 (2 * μ + 1) ≤ 2 ^ max 1 (Nat.clog 2 (2 * μ + 1)) :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  omega

private lemma PTree_le (μ : ℕ) : PTree μ ≤ 4 * (μ + 1) := by
  unfold PTree KTree
  by_cases hc : Nat.clog 2 (2 * μ + 1) ≤ 1
  · rw [max_eq_left hc]; omega
  · push Not at hc
    rw [max_eq_right (le_of_lt hc)]
    have hgt1 : 1 < 2 * μ + 1 := by
      by_contra h1
      have heq1 : 2 * μ + 1 = 1 := by omega
      rw [heq1] at hc; simp at hc
    have hprev : 2 ^ (Nat.clog 2 (2 * μ + 1) - 1) < 2 * μ + 1 :=
      Nat.pow_pred_clog_lt_self (by omega) hgt1
    have hpow : 2 ^ Nat.clog 2 (2 * μ + 1) = 2 * 2 ^ (Nat.clog 2 (2 * μ + 1) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 0 < Nat.clog 2 (2 * μ + 1)), pow_succ, mul_comm]
    omega

private lemma HTree_ge_three (μ : ℕ) : 3 ≤ HTree μ := by
  unfold HTree; have := PTree_ge_two μ; omega

private lemma HTree_le_ETree (μ : ℕ) : HTree μ ≤ ETree μ := by
  unfold HTree ETree; have := PTree_ge_two μ; omega

private lemma HTree_le (μ : ℕ) : HTree μ ≤ 8 * (μ + 1) := by
  unfold HTree; have := PTree_le μ; omega

private lemma ETree_le (μ : ℕ) : ETree μ ≤ 12 * (μ + 1) := by
  unfold ETree; have := PTree_le μ; omega

private def leafShift (μ : ℕ) (m : Fin (PTree μ)) : Fin μ → Bool :=
  if m.1 < μ then fun j => decide (j.1 ≤ m.1)
  else if m.1 < 2 * μ then fun j => decide (j.1 = m.1 - μ)
  else fun _ => false

private def treeSrc (μ : ℕ) (e : Fin (ETree μ)) : Fin (HTree μ) :=
  if _ : e.1 < 2 * PTree μ - 2 then
    ⟨(e.1 + 2) / 2 - 1, by unfold HTree; have := PTree_ge_two μ; omega⟩
  else
    ⟨PTree μ - 1 + (e.1 - (2 * PTree μ - 2)), by
      have he := e.2; unfold HTree ETree at *; have := PTree_ge_two μ; omega⟩

private def treeDst (μ : ℕ) (e : Fin (ETree μ)) : Fin (HTree μ) :=
  if _ : e.1 < 2 * PTree μ - 2 then
    ⟨e.1 + 1, by unfold HTree; have := PTree_ge_two μ; omega⟩
  else
    ⟨PTree μ - 1 + (e.1 - (2 * PTree μ - 2)), by
      have he := e.2; unfold HTree ETree at *; have := PTree_ge_two μ; omega⟩

private def treeShift (μ : ℕ) (e : Fin (ETree μ)) : Fin μ → Bool :=
  if _ : e.1 < 2 * PTree μ - 2 then
    fun _ => false
  else
    leafShift μ ⟨e.1 - (2 * PTree μ - 2), by
      have he := e.2; unfold ETree at *; have := PTree_ge_two μ; omega⟩

private def treeLocalDeg (μ u : ℕ) (v : Fin (HTree μ)) : ℕ :=
  if v.1 = 0 then 2 * u else 3 * u

private def treeLocalPort (μ u : ℕ) (v : Fin (HTree μ)) (p' : Fin (treeLocalDeg μ u v)) :
    Σ _e : Fin (ETree μ), Fin u × Bool :=
  have hP : 2 ≤ PTree μ := PTree_ge_two μ
  if hv0 : v.1 = 0 then
    if hp : p'.1 < u then
      ⟨⟨0, by unfold ETree; omega⟩, (⟨p'.1, hp⟩, false)⟩
    else
      ⟨⟨1, by unfold ETree; omega⟩, (⟨p'.1 - u, by have h := p'.2; simp [treeLocalDeg, hv0] at h; omega⟩, false)⟩
  else if hvI : v.1 < PTree μ - 1 then
    if hp1 : p'.1 < u then
      ⟨⟨v.1 - 1, by unfold ETree; omega⟩, (⟨p'.1, hp1⟩, true)⟩
    else if hp2 : p'.1 < 2 * u then
      ⟨⟨2 * v.1, by unfold ETree; omega⟩, (⟨p'.1 - u, by omega⟩, false)⟩
    else
      ⟨⟨2 * v.1 + 1, by unfold ETree; omega⟩,
        (⟨p'.1 - 2 * u, by have h := p'.2; simp [treeLocalDeg, hv0] at h; omega⟩, false)⟩
  else
    if hp1 : p'.1 < u then
      ⟨⟨v.1 - 1, by have hv := v.2; unfold HTree ETree at *; omega⟩, (⟨p'.1, hp1⟩, true)⟩
    else if hp2 : p'.1 < 2 * u then
      ⟨⟨(2 * PTree μ - 2) + (v.1 + 1 - PTree μ), by have hv := v.2; unfold HTree ETree at *; omega⟩,
        (⟨p'.1 - u, by omega⟩, false)⟩
    else
      ⟨⟨(2 * PTree μ - 2) + (v.1 + 1 - PTree μ), by have hv := v.2; unfold HTree ETree at *; omega⟩,
        (⟨p'.1 - 2 * u, by have h := p'.2; simp [treeLocalDeg, hv0] at h; omega⟩, true)⟩

private lemma treeLocalPort_valid (μ u : ℕ) (v : Fin (HTree μ)) (p' : Fin (treeLocalDeg μ u v)) :
    let info := treeLocalPort μ u v p'
    (info.2.2 = false → treeSrc μ info.1 = v) ∧
    (info.2.2 = true → treeDst μ info.1 = v) := by
  have hP : 2 ≤ PTree μ := PTree_ge_two μ
  have hv_lt : v.1 < 2 * PTree μ - 1 := v.2
  unfold treeLocalPort
  dsimp only
  split_ifs
  all_goals
    constructor <;> intro h <;> try (cases h)
    all_goals
      ext
      dsimp only [treeSrc, treeDst]
      split_ifs <;> dsimp only <;> omega

private lemma treeLocalPort_inj (μ u : ℕ) (v : Fin (HTree μ)) :
    Function.Injective (treeLocalPort μ u v) := by
  intro p₁ p₂ heq
  have hP : 2 ≤ PTree μ := PTree_ge_two μ
  unfold treeLocalPort at heq
  by_cases hv0 : v.1 = 0
  · simp only [hv0, dite_true] at heq
    split_ifs at heq with h1 h2 h2
    · ext; have := congrArg (fun s => s.2.1.1) heq; dsimp only at this; exact this
    · have := congrArg (fun s => s.1.1) heq; dsimp only at this; omega
    · have := congrArg (fun s => s.1.1) heq; dsimp only at this; omega
    · ext; have := congrArg (fun s => s.2.1.1) heq; dsimp only at this; omega
  · simp only [hv0, dite_false] at heq
    by_cases hvI : v.1 < PTree μ - 1
    · simp only [hvI, dite_true] at heq
      split_ifs at heq
      all_goals
        first
        | (ext; have := congrArg (fun s => s.2.1.1) heq; dsimp only at this; omega)
        | (have := congrArg (fun s => s.1.1) heq; dsimp only at this; omega)
    · simp only [hvI, dite_false] at heq
      split_ifs at heq
      all_goals
        first
        | (ext; have := congrArg (fun s => s.2.1.1) heq; dsimp only at this; omega)
        | (have := congrArg (fun s => s.1.1) heq; dsimp only at this; omega)
        | (have := congrArg (fun s => s.2.2) heq; dsimp only at this; cases this)

private lemma card_pair_le_two {α : Type} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α).card ≤ 2 :=
  le_trans (Finset.card_insert_le a {b}) (by simp)

private lemma tree_deg_le_three (μ : ℕ) (v : Fin (HTree μ)) :
    (Finset.univ.filter (fun e : Fin (ETree μ) => treeSrc μ e = v)).card +
    (Finset.univ.filter (fun e : Fin (ETree μ) => treeDst μ e = v)).card ≤ 3 := by
  have hP : 2 ≤ PTree μ := PTree_ge_two μ
  have hv_lt : v.1 < 2 * PTree μ - 1 := v.2
  have hE_eq : ETree μ = 3 * PTree μ - 2 := rfl
  by_cases hv0 : v.1 = 0
  · have hsrc : (Finset.univ.filter (fun e : Fin (ETree μ) => treeSrc μ e = v)).card ≤ 2 := by
      let e0 : Fin (ETree μ) := ⟨0, by omega⟩
      let e1 : Fin (ETree μ) := ⟨1, by omega⟩
      have hsub : Finset.univ.filter (fun e : Fin (ETree μ) => treeSrc μ e = v) ⊆ {e0, e1} := by
        intro e he
        have heq := congrArg Fin.val (Finset.mem_filter.mp he).2
        dsimp only [treeSrc] at heq
        split_ifs at heq with h1
        · dsimp only at heq
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, e0, e1]; omega
        · dsimp only at heq; omega
      exact le_trans (Finset.card_le_card hsub) (card_pair_le_two e0 e1)
    have hdst : (Finset.univ.filter (fun e : Fin (ETree μ) => treeDst μ e = v)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ heq
      have hval := congrArg Fin.val heq
      dsimp only [treeDst] at hval
      split_ifs at hval <;> dsimp only at hval <;> omega
    omega
  · by_cases hvI : v.1 < PTree μ - 1
    · have hsrc : (Finset.univ.filter (fun e : Fin (ETree μ) => treeSrc μ e = v)).card ≤ 2 := by
        let eL : Fin (ETree μ) := ⟨2 * v.1, by omega⟩
        let eR : Fin (ETree μ) := ⟨2 * v.1 + 1, by omega⟩
        have hsub : Finset.univ.filter (fun e : Fin (ETree μ) => treeSrc μ e = v) ⊆ {eL, eR} := by
          intro e he
          have heq := congrArg Fin.val (Finset.mem_filter.mp he).2
          dsimp only [treeSrc] at heq
          split_ifs at heq with h1
          · dsimp only at heq
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, eL, eR]; omega
          · dsimp only at heq; omega
        exact le_trans (Finset.card_le_card hsub) (card_pair_le_two eL eR)
      have hdst : (Finset.univ.filter (fun e : Fin (ETree μ) => treeDst μ e = v)).card ≤ 1 := by
        let eP : Fin (ETree μ) := ⟨v.1 - 1, by omega⟩
        have hsub : Finset.univ.filter (fun e : Fin (ETree μ) => treeDst μ e = v) ⊆ {eP} := by
          intro e he
          have heq := congrArg Fin.val (Finset.mem_filter.mp he).2
          dsimp only [treeDst] at heq
          split_ifs at heq with h1
          · dsimp only at heq
            simp only [Finset.mem_singleton, Fin.ext_iff, eP]; omega
          · dsimp only at heq; omega
        exact le_trans (Finset.card_le_card hsub) (by simp)
      omega
    · have hsrc : (Finset.univ.filter (fun e : Fin (ETree μ) => treeSrc μ e = v)).card ≤ 1 := by
        let eM : Fin (ETree μ) := ⟨(2 * PTree μ - 2) + (v.1 + 1 - PTree μ), by omega⟩
        have hsub : Finset.univ.filter (fun e : Fin (ETree μ) => treeSrc μ e = v) ⊆ {eM} := by
          intro e he
          have heq := congrArg Fin.val (Finset.mem_filter.mp he).2
          dsimp only [treeSrc] at heq
          split_ifs at heq with h1
          · dsimp only at heq; omega
          · dsimp only at heq
            simp only [Finset.mem_singleton, Fin.ext_iff, eM]; omega
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hdst : (Finset.univ.filter (fun e : Fin (ETree μ) => treeDst μ e = v)).card ≤ 2 := by
        let eP : Fin (ETree μ) := ⟨v.1 - 1, by omega⟩
        let eM : Fin (ETree μ) := ⟨(2 * PTree μ - 2) + (v.1 + 1 - PTree μ), by omega⟩
        have hsub : Finset.univ.filter (fun e : Fin (ETree μ) => treeDst μ e = v) ⊆ {eP, eM} := by
          intro e he
          have heq := congrArg Fin.val (Finset.mem_filter.mp he).2
          dsimp only [treeDst] at heq
          split_ifs at heq with h1
          · dsimp only at heq
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, eP, eM]; omega
          · dsimp only at heq
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, eP, eM]; omega
        exact le_trans (Finset.card_le_card hsub) (card_pair_le_two eP eM)
      omega

/-! ## Section 3: Bundled bucketing context `BktCtx` and slot helpers -/

private structure BktCtx (p : ℕ) [Fact (Nat.Prime p)] where
  ν : ℕ
  s_exp : ℕ
  hs_lt : s_exp < ν
  u_unit : ℕ
  hu_unit : 1 ≤ u_unit
  numPos0 : ℕ
  numEdges0 : ℕ
  src0 : Fin numEdges0 → Fin numPos0
  dst0 : Fin numEdges0 → Fin numPos0
  shift0 : Fin numEdges0 → (Fin ν → Bool)
  localDeg0 : Fin numPos0 → ℕ
  localPort0 : ∀ v : Fin numPos0, Fin (localDeg0 v) → Σ _e : Fin numEdges0, Fin 1 × Bool
  localPort0_valid : ∀ v p',
    let info := localPort0 v p'
    (info.2.2 = false → src0 info.1 = v) ∧ (info.2.2 = true → dst0 info.1 = v)
  hlocalDeg0 : ∀ v : Fin numPos0, localDeg0 v ≤ 3
  hlocalPort0_inj : Function.Injective
    (fun vp : Σ v : Fin numPos0, Fin (localDeg0 v) => localPort0 vp.1 vp.2)
  hshift0 : ∀ e : Fin numEdges0,
    shift0 e = (fun _ => false) ∨
    (∃ k : Fin ν, shift0 e = fun j => decide (j.1 ≤ k.1)) ∨
    (∃ q : Fin ν, shift0 e = fun j => decide (j = q))

namespace BktCtx

variable {p : ℕ} [Fact (Nat.Prime p)] (ctx : BktCtx p)

private abbrev S : ℕ := 2 ^ ctx.s_exp
private abbrev μ : ℕ := ctx.ν - ctx.s_exp
private abbrev K : ℕ := KTree ctx.μ
private abbrev P : ℕ := PTree ctx.μ
private abbrev H : ℕ := HTree ctx.μ
private abbrev E : ℕ := ETree ctx.μ

private lemma hs_le : ctx.s_exp ≤ ctx.ν := le_of_lt ctx.hs_lt
private lemma hS_pos : 0 < ctx.S := Nat.two_pow_pos ctx.s_exp
private lemma hP_ge2 : 2 ≤ ctx.P := PTree_ge_two ctx.μ
private lemma hH_pos : 1 ≤ ctx.H := le_trans (by omega) (HTree_ge_three ctx.μ)

private def u : ℕ :=
  ((2 * ctx.S * ctx.numEdges0 + ctx.u_unit - 1) / ctx.u_unit + 1) * ctx.u_unit

private lemma hu_pos : 1 ≤ ctx.u := by
  unfold u
  have h1 : 1 ≤ (2 * ctx.S * ctx.numEdges0 + ctx.u_unit - 1) / ctx.u_unit + 1 :=
    Nat.succ_le_succ (Nat.zero_le _)
  have hu := ctx.hu_unit
  nlinarith

private lemma hu_dvd : ctx.u_unit ∣ ctx.u := dvd_mul_left _ _

private lemma hu_gt : 2 * ctx.S * ctx.numEdges0 < ctx.u := by
  unfold u
  set N := 2 * ctx.S * ctx.numEdges0 + ctx.u_unit - 1
  have hu := ctx.hu_unit
  have hmod := Nat.div_add_mod N ctx.u_unit
  have hlt := Nat.mod_lt N (by omega : 0 < ctx.u_unit)
  have hmul : (N / ctx.u_unit + 1) * ctx.u_unit = ctx.u_unit * (N / ctx.u_unit) + ctx.u_unit := by ring
  rw [hmul]; omega

private lemma hu_le : ctx.u ≤ 2 * ctx.S * ctx.numEdges0 + 2 * ctx.u_unit := by
  unfold u
  set N := 2 * ctx.S * ctx.numEdges0 + ctx.u_unit - 1
  have hu := ctx.hu_unit
  have hdiv : N / ctx.u_unit * ctx.u_unit ≤ N := Nat.div_mul_le_self N ctx.u_unit
  have hmul : (N / ctx.u_unit + 1) * ctx.u_unit = N / ctx.u_unit * ctx.u_unit + ctx.u_unit := by ring
  rw [hmul]; omega

private lemma edgeRow_lt_u (e0 : Fin ctx.numEdges0) (r : ℕ) (hr : r < ctx.S) :
    e0.1 * ctx.S + r < ctx.u := by
  have hle : (e0.1 + 1) * ctx.S ≤ ctx.numEdges0 * ctx.S := Nat.mul_le_mul_right ctx.S e0.2
  have hmul : ctx.numEdges0 * ctx.S = ctx.S * ctx.numEdges0 := mul_comm _ _
  have hu := ctx.hu_gt
  nlinarith

private lemma baseSlot_lt_u (e0 : Fin ctx.numEdges0) (r : ℕ) (hr : r < ctx.S) (side : Bool) :
    2 * (e0.1 * ctx.S + r) + (if side then 1 else 0) < ctx.u := by
  have hle : (e0.1 + 1) * ctx.S ≤ ctx.numEdges0 * ctx.S := Nat.mul_le_mul_right ctx.S e0.2
  have hmul : ctx.numEdges0 * ctx.S = ctx.S * ctx.numEdges0 := mul_comm _ _
  have hu := ctx.hu_gt
  cases side
  · simp only [Bool.false_eq_true, ite_false]; nlinarith
  · simp only [ite_true]; nlinarith

private def isIntra (e : Fin ctx.numEdges0) : Bool :=
  decide (splitHi (s_exp := ctx.s_exp) (ctx.shift0 e) = fun _ => false)

private lemma isIntra_iff (e : Fin ctx.numEdges0) :
    ctx.isIntra e = true ↔ splitHi (s_exp := ctx.s_exp) (ctx.shift0 e) = fun _ => false := by
  unfold isIntra; simp only [decide_eq_true_eq]

private def maskIdx (e : Fin ctx.numEdges0) : Fin ctx.P :=
  let sh := splitHi (s_exp := ctx.s_exp) (ctx.shift0 e)
  if h1 : ∃ m : Fin ctx.μ, sh = fun j => decide (j.1 ≤ m.1) then
    ⟨(Classical.choose h1).1,
      lt_trans (Classical.choose h1).2 (by change ctx.μ < PTree ctx.μ; have := two_mul_lt_PTree ctx.μ; omega)⟩
  else if h2 : ∃ q : Fin ctx.μ, sh = fun j => decide (j.1 = q.1) then
    ⟨ctx.μ + (Classical.choose h2).1,
      by change ctx.μ + (Classical.choose h2).1 < PTree ctx.μ
         have := (Classical.choose h2).2; have := two_mul_lt_PTree ctx.μ; omega⟩
  else ⟨0, by have := ctx.hP_ge2; omega⟩

private lemma leafShift_maskIdx (e : Fin ctx.numEdges0) (hinter : ctx.isIntra e = false) :
    leafShift ctx.μ (ctx.maskIdx e) = splitHi (s_exp := ctx.s_exp) (ctx.shift0 e) := by
  have hne : splitHi (s_exp := ctx.s_exp) (ctx.shift0 e) ≠ fun _ => false := by
    intro heq
    have := (ctx.isIntra_iff e).mpr heq
    rw [this] at hinter; cases hinter
  have hex : (∃ m : Fin ctx.μ, splitHi (s_exp := ctx.s_exp) (ctx.shift0 e) = fun j => decide (j.1 ≤ m.1)) ∨
             (∃ q : Fin ctx.μ, splitHi (s_exp := ctx.s_exp) (ctx.shift0 e) = fun j => decide (j.1 = q.1)) := by
    rcases ctx.hshift0 e with h0 | ⟨k, hk⟩ | ⟨q, hq⟩
    · exfalso; apply hne; funext j; simp [splitHi, h0]
    · by_cases hks : k.1 < ctx.s_exp
      · exfalso; apply hne; funext j; simp only [splitHi, hk]; apply decide_eq_false; omega
      · left; refine ⟨⟨k.1 - ctx.s_exp, by change k.1 - ctx.s_exp < ctx.ν - ctx.s_exp; have := k.2; omega⟩, ?_⟩
        funext j; simp only [splitHi, hk]; congr 1; exact propext (by omega)
    · by_cases hqs : q.1 < ctx.s_exp
      · exfalso; apply hne; funext j; simp only [splitHi, hq]
        apply decide_eq_false; intro heq; have := congrArg Fin.val heq; simp at this; omega
      · right; refine ⟨⟨q.1 - ctx.s_exp, by change q.1 - ctx.s_exp < ctx.ν - ctx.s_exp; have := q.2; omega⟩, ?_⟩
        funext j; simp only [splitHi, hq]; congr 1
        exact propext ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
                       fun h => by ext; simp; omega⟩
  unfold maskIdx leafShift
  by_cases h1 : ∃ m : Fin ctx.μ, splitHi (s_exp := ctx.s_exp) (ctx.shift0 e) = fun j => decide (j.1 ≤ m.1)
  · simp only [h1, dite_true, (Classical.choose h1).2, ite_true]
    exact (Classical.choose_spec h1).symm
  · have h2 : ∃ q : Fin ctx.μ, splitHi (s_exp := ctx.s_exp) (ctx.shift0 e) = fun j => decide (j.1 = q.1) :=
      hex.resolve_left h1
    have hnot : ¬ (ctx.μ + (Classical.choose h2).1 < ctx.μ) := by omega
    have hlt2 : ctx.μ + (Classical.choose h2).1 < 2 * ctx.μ := by
      have := (Classical.choose h2).2; omega
    simp only [h1, h2, dite_false, dite_true, hnot, hlt2, ite_false, ite_true,
      Nat.add_sub_cancel_left]
    exact (Classical.choose_spec h2).symm

private def slotEdge (b : ℕ) : ℕ := (b / 2) / ctx.S
private def slotRow (b : ℕ) : ℕ := (b / 2) % ctx.S
private lemma slotRow_lt (b : ℕ) : ctx.slotRow b < ctx.S := Nat.mod_lt _ ctx.hS_pos
private def slotIsDst (b : ℕ) : Bool := decide (b % 2 = 1)
private def loopEdge (b : ℕ) : ℕ := b / ctx.S
private def loopRow (b : ℕ) : ℕ := b % ctx.S
private lemma loopRow_lt (b : ℕ) : ctx.loopRow b < ctx.S := Nat.mod_lt _ ctx.hS_pos

private def isActiveTreeSlot (b : ℕ) : Bool :=
  if h : ctx.slotEdge b < ctx.numEdges0 then !ctx.isIntra ⟨ctx.slotEdge b, h⟩ else false

private def treeSlotLeaf (b : ℕ) : ℕ :=
  if h : ctx.slotEdge b < ctx.numEdges0 then (ctx.maskIdx ⟨ctx.slotEdge b, h⟩).1 else 0

private def isActiveLoopSlot (m b : ℕ) : Bool :=
  if h : ctx.loopEdge b < ctx.numEdges0 then
    !ctx.isIntra ⟨ctx.loopEdge b, h⟩ && decide ((ctx.maskIdx ⟨ctx.loopEdge b, h⟩).1 = m)
  else false

private def partnerSlot (b : Fin ctx.u) : ℕ :=
  if h : ctx.slotEdge b.1 < ctx.numEdges0 then
    let e0 : Fin ctx.numEdges0 := ⟨ctx.slotEdge b.1, h⟩
    let y0 : Fin ctx.s_exp → Bool := natToBits ctx.s_exp (ctx.slotRow b.1)
    let τlo : Fin ctx.s_exp → Bool := splitLo ctx.hs_le (ctx.shift0 e0)
    if slotIsDst b.1 then
      e0.1 * ctx.S + bitsToNat (xorVec y0 τlo)
    else
      e0.1 * ctx.S + ctx.slotRow b.1
  else 0

private lemma partnerSlot_lt (b : Fin ctx.u) : ctx.partnerSlot b < ctx.u := by
  unfold partnerSlot
  split_ifs with h1 h2
  · exact ctx.edgeRow_lt_u ⟨ctx.slotEdge b.1, h1⟩ _ (bitsToNat_lt _)
  · exact ctx.edgeRow_lt_u ⟨ctx.slotEdge b.1, h1⟩ _ (ctx.slotRow_lt b.1)
  · exact ctx.hu_pos

private def isMatchPar (m : ℕ) (b : Fin ctx.u) : Bool :=
  ctx.isActiveTreeSlot b.1 && decide (ctx.treeSlotLeaf b.1 = m)

/-! ## Section 4: Non-root constant trivalent `TensorNet`s -/

private def internalNodeNet (v : Fin ctx.H) (hv0 : v.1 ≠ 0) :
    TensorNet (ZMod p) (treeLocalDeg ctx.μ ctx.u v) :=
  let h := v.1 + 1
  { numVerts := ctx.u
    numIntEdges := 0
    deg := fun _ => 3
    wire := fun b q =>
      Sum.inr ⟨q.1 * ctx.u + b.1, by
        simp only [treeLocalDeg, hv0, ite_false]
        have hb := b.2; have hq : q.1 ≤ 2 := by omega
        nlinarith⟩
    int_deg_le_two := fun e => Fin.elim0 e
    ext_deg_le_one := fun extB => by
      apply Finset.card_le_one.mpr
      intro vp₁ h₁ vp₂ h₂
      have heq₁ : vp₁.2.1 * ctx.u + vp₁.1.1 = extB.1 :=
        congrArg Fin.val (Sum.inr.inj (Finset.mem_filter.mp h₁).2)
      have heq₂ : vp₂.2.1 * ctx.u + vp₂.1.1 = extB.1 :=
        congrArg Fin.val (Sum.inr.inj (Finset.mem_filter.mp h₂).2)
      have hb₁ := vp₁.1.2; have hb₂ := vp₂.1.2
      have hu_pos : 0 < ctx.u := ctx.hu_pos
      have hq : vp₁.2.1 = vp₂.2.1 := by
        have hd₁ : (vp₁.2.1 * ctx.u + vp₁.1.1) / ctx.u = vp₁.2.1 := by
          rw [mul_comm vp₁.2.1 ctx.u, Nat.mul_add_div hu_pos, Nat.div_eq_of_lt hb₁, add_zero]
        have hd₂ : (vp₂.2.1 * ctx.u + vp₂.1.1) / ctx.u = vp₂.2.1 := by
          rw [mul_comm vp₂.2.1 ctx.u, Nat.mul_add_div hu_pos, Nat.div_eq_of_lt hb₂, add_zero]
        rw [← hd₁, ← hd₂, heq₁, heq₂]
      have hb : vp₁.1.1 = vp₂.1.1 := by rw [hq] at heq₁; omega
      cases vp₁; cases vp₂
      congr 1 <;> exact Fin.ext ‹_›
    table := fun b a =>
      let act := ctx.isActiveTreeSlot b.1
      let m := ctx.treeSlotLeaf b.1
      if act && inSubtree ctx.K (2 * h) m then
        if a 0 = a 1 ∧ a 2 = false then 1 else 0
      else if act && inSubtree ctx.K (2 * h + 1) m then
        if a 0 = a 2 ∧ a 1 = false then 1 else 0
      else
        if a 0 = false ∧ a 1 = false ∧ a 2 = false then 1 else 0 }

private def leafDeg (m : ℕ) (idx : Fin (2 * ctx.u)) : ℕ :=
  if h : idx.1 < ctx.u then
    if ctx.isMatchPar m ⟨idx.1, h⟩ then 2 else 1
  else
    if ctx.isActiveLoopSlot m (idx.1 - ctx.u) then 0 else 1

private def leafWireIdx (v : Fin ctx.H) (hv0 : v.1 ≠ 0)
    (idx : Fin (2 * ctx.u)) (q : Fin (ctx.leafDeg (v.1 + 1 - ctx.P) idx)) :
    Fin (treeLocalDeg ctx.μ ctx.u v) :=
  let m := v.1 + 1 - ctx.P
  if h : idx.1 < ctx.u then
    let b : Fin ctx.u := ⟨idx.1, h⟩
    if ctx.isMatchPar m b then
      if q.1 = 0 then
        ⟨b.1, by simp [treeLocalDeg, hv0]; omega⟩
      else if slotIsDst b.1 then
        ⟨2 * ctx.u + ctx.partnerSlot b, by simp [treeLocalDeg, hv0]; have := ctx.partnerSlot_lt b; omega⟩
      else
        ⟨ctx.u + ctx.partnerSlot b, by simp [treeLocalDeg, hv0]; have := ctx.partnerSlot_lt b; omega⟩
    else
      ⟨b.1, by simp [treeLocalDeg, hv0]; omega⟩
  else
    ⟨ctx.u + (idx.1 - ctx.u), by simp [treeLocalDeg, hv0]; omega⟩

private lemma leafWireIdx_inj (v : Fin ctx.H) (hv0 : v.1 ≠ 0) :
    Function.Injective (fun vp : Σ idx : Fin (2 * ctx.u),
        Fin (ctx.leafDeg (v.1 + 1 - ctx.P) idx) => ctx.leafWireIdx v hv0 vp.1 vp.2) := by
  set m := v.1 + 1 - ctx.P
  have hcase : ∀ (vp : Σ idx : Fin (2 * ctx.u), Fin (ctx.leafDeg m idx)),
      let wv := (ctx.leafWireIdx v hv0 vp.1 vp.2).1
      (wv < ctx.u → vp.1.1 = wv ∧ vp.2.1 = 0) ∧
      (ctx.u ≤ wv ∧ wv < 2 * ctx.u →
        (∃ h : vp.1.1 < ctx.u, ctx.isMatchPar m ⟨vp.1.1, h⟩ = true ∧ slotIsDst vp.1.1 = false ∧
          vp.2.1 = 1 ∧ wv = ctx.u + ctx.partnerSlot ⟨vp.1.1, h⟩ ∧
          ctx.isActiveLoopSlot m (ctx.partnerSlot ⟨vp.1.1, h⟩) = true) ∨
        (ctx.u ≤ vp.1.1 ∧ ctx.isActiveLoopSlot m (vp.1.1 - ctx.u) = false ∧
          vp.2.1 = 0 ∧ wv = ctx.u + (vp.1.1 - ctx.u))) ∧
      (2 * ctx.u ≤ wv →
        ∃ h : vp.1.1 < ctx.u, ctx.isMatchPar m ⟨vp.1.1, h⟩ = true ∧ slotIsDst vp.1.1 = true ∧
          vp.2.1 = 1 ∧ wv = 2 * ctx.u + ctx.partnerSlot ⟨vp.1.1, h⟩) := by
    intro vp
    have hq_lt := vp.2.2
    dsimp only
    by_cases h1 : vp.1.1 < ctx.u
    · by_cases h2 : ctx.isMatchPar m ⟨vp.1.1, h1⟩ = true
      · by_cases hq0 : vp.2.1 = 0
        · have hwv : (ctx.leafWireIdx v hv0 vp.1 vp.2).1 = vp.1.1 := by
            unfold leafWireIdx; simp [m, h1, h2, hq0]
          rw [hwv]
          exact ⟨fun _ => ⟨rfl, hq0⟩, fun ⟨hge, _⟩ => by omega, fun hge => by omega⟩
        · have hq1 : vp.2.1 = 1 := by simp only [leafDeg, h1, h2, dite_true, ite_true] at hq_lt; omega
          by_cases hd : slotIsDst vp.1.1 = true
          · have hwv : (ctx.leafWireIdx v hv0 vp.1 vp.2).1 = 2 * ctx.u + ctx.partnerSlot ⟨vp.1.1, h1⟩ := by
              unfold leafWireIdx; simp [m, h1, h2, hq0, hd]
            rw [hwv]
            have hp_lt := ctx.partnerSlot_lt ⟨vp.1.1, h1⟩
            exact ⟨fun hlt => by omega, fun ⟨_, hlt⟩ => by omega, fun _ => ⟨h1, h2, hd, hq1, rfl⟩⟩
          · have hdf : slotIsDst vp.1.1 = false := Bool.eq_false_iff.mpr hd
            have hwv : (ctx.leafWireIdx v hv0 vp.1 vp.2).1 = ctx.u + ctx.partnerSlot ⟨vp.1.1, h1⟩ := by
              unfold leafWireIdx; simp [m, h1, h2, hq0, hdf]
            rw [hwv]
            have hp_lt := ctx.partnerSlot_lt ⟨vp.1.1, h1⟩
            have hact_loop : ctx.isActiveLoopSlot m (ctx.partnerSlot ⟨vp.1.1, h1⟩) = true := by
              have hm' := h2
              simp only [isMatchPar, Bool.and_eq_true, decide_eq_true_eq] at hm'
              rcases hm' with ⟨hactT, hleaf⟩
              unfold isActiveTreeSlot at hactT
              split_ifs at hactT with he0
              · unfold treeSlotLeaf at hleaf; simp only [he0, dite_true] at hleaf
                have hps : ctx.partnerSlot ⟨vp.1.1, h1⟩ = ctx.slotEdge vp.1.1 * ctx.S + ctx.slotRow vp.1.1 := by
                  unfold partnerSlot; simp [he0, hdf]
                rw [hps]
                have hle_eq : ctx.loopEdge (ctx.slotEdge vp.1.1 * ctx.S + ctx.slotRow vp.1.1) = ctx.slotEdge vp.1.1 := by
                  unfold loopEdge
                  rw [mul_comm (ctx.slotEdge vp.1.1) ctx.S, Nat.mul_add_div ctx.hS_pos,
                      Nat.div_eq_of_lt (ctx.slotRow_lt vp.1.1), add_zero]
                unfold isActiveLoopSlot; rw [hle_eq]; simp [he0, hactT, hleaf]
            exact ⟨fun hlt => by omega, fun _ => Or.inl ⟨h1, h2, hdf, hq1, rfl, hact_loop⟩, fun hge => by omega⟩
      · have hq0 : vp.2.1 = 0 := by simp [leafDeg, h1, h2] at hq_lt; omega
        have hwv : (ctx.leafWireIdx v hv0 vp.1 vp.2).1 = vp.1.1 := by
          unfold leafWireIdx; simp [m, h1, h2]
        rw [hwv]
        exact ⟨fun _ => ⟨rfl, hq0⟩, fun ⟨hge, _⟩ => by omega, fun hge => by omega⟩
    · have hal : ctx.isActiveLoopSlot m (vp.1.1 - ctx.u) = false := by
        by_contra hne
        have ht := Bool.eq_true_of_not_eq_false hne
        simp [leafDeg, h1, ht] at hq_lt
      have hq0 : vp.2.1 = 0 := by simp [leafDeg, h1, hal] at hq_lt; omega
      have hwv : (ctx.leafWireIdx v hv0 vp.1 vp.2).1 = ctx.u + (vp.1.1 - ctx.u) := by
        unfold leafWireIdx; simp [h1]
      rw [hwv]
      have hvu : vp.1.1 < 2 * ctx.u := vp.1.2
      exact ⟨fun hlt => by omega, fun _ => Or.inr ⟨by omega, hal, hq0, rfl⟩, fun hge => by omega⟩
  intro vp₁ vp₂ heq
  set wv := (ctx.leafWireIdx v hv0 vp₁.1 vp₁.2).1
  have heq_val : (ctx.leafWireIdx v hv0 vp₂.1 vp₂.2).1 = wv := congrArg Fin.val heq.symm
  have hc₁ := hcase vp₁
  have hc₂ := hcase vp₂
  dsimp only at hc₁ hc₂
  rw [heq_val] at hc₂
  have hfin : ∀ (hv : vp₁.1.1 = vp₂.1.1) (hq : vp₁.2.1 = vp₂.2.1), vp₁ = vp₂ := by
    intro hv hq; rcases vp₁ with ⟨i₁, q₁⟩; rcases vp₂ with ⟨i₂, q₂⟩
    have hi : i₁ = i₂ := Fin.ext hv; subst hi; congr 1; exact Fin.ext hq
  by_cases hlt1 : wv < ctx.u
  · exact hfin (by linarith [(hc₁.1 hlt1).1, (hc₂.1 hlt1).1])
               (by linarith [(hc₁.1 hlt1).2, (hc₂.1 hlt1).2])
  · by_cases hlt2 : wv < 2 * ctx.u
    · rcases hc₁.2.1 ⟨by omega, hlt2⟩ with ⟨h1, hm1, hd1, hq1, hw1, ha1⟩ | ⟨hge1, ha1, hq1, hw1⟩
      · rcases hc₂.2.1 ⟨by omega, hlt2⟩ with ⟨h2, hm2, hd2, hq2, hw2, _⟩ | ⟨hge2, ha2, _, hw2⟩
        · have hp_eq : ctx.partnerSlot ⟨vp₁.1.1, h1⟩ = ctx.partnerSlot ⟨vp₂.1.1, h2⟩ := by omega
          simp only [isMatchPar, Bool.and_eq_true, isActiveTreeSlot] at hm1 hm2
          have he1 : ctx.slotEdge vp₁.1.1 < ctx.numEdges0 := by by_contra hn; simp [hn] at hm1
          have he2 : ctx.slotEdge vp₂.1.1 < ctx.numEdges0 := by by_contra hn; simp [hn] at hm2
          unfold partnerSlot at hp_eq
          simp only [he1, he2, hd1, hd2, dite_true, Bool.false_eq_true, ite_false] at hp_eq
          have hdiv1 : (ctx.slotEdge vp₁.1.1 * ctx.S + ctx.slotRow vp₁.1.1) / ctx.S = ctx.slotEdge vp₁.1.1 := by
            rw [mul_comm _ ctx.S, Nat.mul_add_div ctx.hS_pos, Nat.div_eq_of_lt (ctx.slotRow_lt _), add_zero]
          have hdiv2 : (ctx.slotEdge vp₂.1.1 * ctx.S + ctx.slotRow vp₂.1.1) / ctx.S = ctx.slotEdge vp₂.1.1 := by
            rw [mul_comm _ ctx.S, Nat.mul_add_div ctx.hS_pos, Nat.div_eq_of_lt (ctx.slotRow_lt _), add_zero]
          have hedge_eq : ctx.slotEdge vp₁.1.1 = ctx.slotEdge vp₂.1.1 := by rw [← hdiv1, ← hdiv2, hp_eq]
          have hrow_eq : ctx.slotRow vp₁.1.1 = ctx.slotRow vp₂.1.1 := by rw [hedge_eq] at hp_eq; omega
          have hdiv2_eq : vp₁.1.1 / 2 = vp₂.1.1 / 2 := by
            have hs1 := Nat.div_add_mod (vp₁.1.1 / 2) ctx.S
            have hs2 := Nat.div_add_mod (vp₂.1.1 / 2) ctx.S
            have heq' : (vp₁.1.1 / 2) / ctx.S = (vp₂.1.1 / 2) / ctx.S := hedge_eq
            have hreq' : (vp₁.1.1 / 2) % ctx.S = (vp₂.1.1 / 2) % ctx.S := hrow_eq
            rw [heq', hreq'] at hs1; omega
          have hmod1 : vp₁.1.1 % 2 = 0 := by unfold slotIsDst at hd1; simp at hd1; omega
          have hmod2 : vp₂.1.1 % 2 = 0 := by unfold slotIsDst at hd2; simp at hd2; omega
          exact hfin (by omega) (by omega)
        · have hp_eq : ctx.partnerSlot ⟨vp₁.1.1, h1⟩ = vp₂.1.1 - ctx.u := by omega
          rw [hp_eq] at ha1; rw [ha1] at ha2; cases ha2
      · rcases hc₂.2.1 ⟨by omega, hlt2⟩ with ⟨h2, _, _, _, hw2, ha2⟩ | ⟨hge2, _, hq2, hw2⟩
        · have hp_eq : ctx.partnerSlot ⟨vp₂.1.1, h2⟩ = vp₁.1.1 - ctx.u := by omega
          rw [hp_eq] at ha2; rw [ha2] at ha1; cases ha1
        · exact hfin (by omega) (by omega)
    · rcases hc₁.2.2 (by omega) with ⟨h1, hm1, hd1, hq1, hw1⟩
      rcases hc₂.2.2 (by omega) with ⟨h2, hm2, hd2, hq2, hw2⟩
      have hp_eq : ctx.partnerSlot ⟨vp₁.1.1, h1⟩ = ctx.partnerSlot ⟨vp₂.1.1, h2⟩ := by omega
      simp only [isMatchPar, Bool.and_eq_true, isActiveTreeSlot] at hm1 hm2
      have he1 : ctx.slotEdge vp₁.1.1 < ctx.numEdges0 := by by_contra hn; simp [hn] at hm1
      have he2 : ctx.slotEdge vp₂.1.1 < ctx.numEdges0 := by by_contra hn; simp [hn] at hm2
      unfold partnerSlot at hp_eq
      simp only [he1, he2, hd1, hd2, dite_true, ite_true] at hp_eq
      have hdiv1 : (ctx.slotEdge vp₁.1.1 * ctx.S +
          bitsToNat (xorVec (natToBits ctx.s_exp (ctx.slotRow vp₁.1.1))
            (splitLo ctx.hs_le (ctx.shift0 ⟨ctx.slotEdge vp₁.1.1, he1⟩)))) / ctx.S = ctx.slotEdge vp₁.1.1 := by
        rw [mul_comm _ ctx.S, Nat.mul_add_div ctx.hS_pos, Nat.div_eq_of_lt (bitsToNat_lt _), add_zero]
      have hdiv2 : (ctx.slotEdge vp₂.1.1 * ctx.S +
          bitsToNat (xorVec (natToBits ctx.s_exp (ctx.slotRow vp₂.1.1))
            (splitLo ctx.hs_le (ctx.shift0 ⟨ctx.slotEdge vp₂.1.1, he2⟩)))) / ctx.S = ctx.slotEdge vp₂.1.1 := by
        rw [mul_comm _ ctx.S, Nat.mul_add_div ctx.hS_pos, Nat.div_eq_of_lt (bitsToNat_lt _), add_zero]
      have hedge_eq : ctx.slotEdge vp₁.1.1 = ctx.slotEdge vp₂.1.1 := by rw [← hdiv1, ← hdiv2, hp_eq]
      have hbx_eq : bitsToNat (xorVec (natToBits ctx.s_exp (ctx.slotRow vp₁.1.1))
            (splitLo ctx.hs_le (ctx.shift0 ⟨ctx.slotEdge vp₁.1.1, he1⟩))) =
          bitsToNat (xorVec (natToBits ctx.s_exp (ctx.slotRow vp₂.1.1))
            (splitLo ctx.hs_le (ctx.shift0 ⟨ctx.slotEdge vp₂.1.1, he2⟩))) := by
        have hmul_eq : ctx.slotEdge vp₁.1.1 * ctx.S = ctx.slotEdge vp₂.1.1 * ctx.S :=
          congrArg (· * ctx.S) hedge_eq
        linarith
      have hfin_e : (⟨ctx.slotEdge vp₁.1.1, he1⟩ : Fin ctx.numEdges0) = ⟨ctx.slotEdge vp₂.1.1, he2⟩ :=
        Fin.ext hedge_eq
      have hsh_eq : splitLo ctx.hs_le (ctx.shift0 ⟨ctx.slotEdge vp₁.1.1, he1⟩) =
          splitLo ctx.hs_le (ctx.shift0 ⟨ctx.slotEdge vp₂.1.1, he2⟩) := by rw [hfin_e]
      rw [hsh_eq] at hbx_eq
      have hxvec_eq : xorVec (natToBits ctx.s_exp (ctx.slotRow vp₁.1.1))
            (splitLo ctx.hs_le (ctx.shift0 ⟨ctx.slotEdge vp₂.1.1, he2⟩)) =
          xorVec (natToBits ctx.s_exp (ctx.slotRow vp₂.1.1))
            (splitLo ctx.hs_le (ctx.shift0 ⟨ctx.slotEdge vp₂.1.1, he2⟩)) := by
        have := congrArg (natToBits ctx.s_exp) hbx_eq
        simpa [natToBits_bitsToNat] using this
      have hnb_eq : natToBits ctx.s_exp (ctx.slotRow vp₁.1.1) = natToBits ctx.s_exp (ctx.slotRow vp₂.1.1) := by
        funext j; have hj := congrFun hxvec_eq j; simp only [xorVec] at hj
        cases h_a : natToBits ctx.s_exp (ctx.slotRow vp₁.1.1) j <;>
          cases h_b : natToBits ctx.s_exp (ctx.slotRow vp₂.1.1) j <;>
          cases h_c : splitLo ctx.hs_le (ctx.shift0 ⟨ctx.slotEdge vp₂.1.1, he2⟩) j <;>
          simp [h_a, h_b, h_c] at hj ⊢
      have hrow_eq : ctx.slotRow vp₁.1.1 = ctx.slotRow vp₂.1.1 := by
        have := congrArg bitsToNat hnb_eq
        rw [bitsToNat_natToBits (ctx.slotRow_lt _),
            bitsToNat_natToBits (ctx.slotRow_lt _)] at this
        exact this
      have hdiv2_eq : vp₁.1.1 / 2 = vp₂.1.1 / 2 := by
        have hs1 := Nat.div_add_mod (vp₁.1.1 / 2) ctx.S
        have hs2 := Nat.div_add_mod (vp₂.1.1 / 2) ctx.S
        have heq' : (vp₁.1.1 / 2) / ctx.S = (vp₂.1.1 / 2) / ctx.S := hedge_eq
        have hreq' : (vp₁.1.1 / 2) % ctx.S = (vp₂.1.1 / 2) % ctx.S := hrow_eq
        rw [heq', hreq'] at hs1; omega
      have hmod1 : vp₁.1.1 % 2 = 1 := by unfold slotIsDst at hd1; simpa using hd1
      have hmod2 : vp₂.1.1 % 2 = 1 := by unfold slotIsDst at hd2; simpa using hd2
      exact hfin (by omega) (by omega)

private def leafNodeNet (v : Fin ctx.H) (hv0 : v.1 ≠ 0) :
    TensorNet (ZMod p) (treeLocalDeg ctx.μ ctx.u v) :=
  let m := v.1 + 1 - ctx.P
  { numVerts := 2 * ctx.u
    numIntEdges := 0
    deg := ctx.leafDeg m
    wire := fun idx q => Sum.inr (ctx.leafWireIdx v hv0 idx q)
    int_deg_le_two := fun e => Fin.elim0 e
    ext_deg_le_one := fun extB => by
      apply Finset.card_le_one.mpr
      intro vp₁ h₁ vp₂ h₂
      exact ctx.leafWireIdx_inj v hv0
        ((Sum.inr.inj (Finset.mem_filter.mp h₁).2).trans (Sum.inr.inj (Finset.mem_filter.mp h₂).2).symm)
    table := fun idx a =>
      if h : idx.1 < ctx.u then
        if hm : ctx.isMatchPar m ⟨idx.1, h⟩ = true then
          if a ⟨0, by simp [leafDeg, h, hm]⟩ = a ⟨1, by simp [leafDeg, h, hm]⟩ then 1 else 0
        else
          if a ⟨0, by simp [leafDeg, h, hm]⟩ = false then 1 else 0
      else
        if ha : ctx.isActiveLoopSlot m (idx.1 - ctx.u) = true then 1
        else if a ⟨0, by simp [leafDeg, h, ha]⟩ = false then 1 else 0 }

private def nonRootNet (v : Fin ctx.H) (hv0 : v.1 ≠ 0) :
    TensorNet (ZMod p) (treeLocalDeg ctx.μ ctx.u v) :=
  if v.1 < ctx.P - 1 then ctx.internalNodeNet v hv0 else ctx.leafNodeNet v hv0

private lemma nonRootNet_props (v : Fin ctx.H) (hv0 : v.1 ≠ 0) :
    let Nv := ctx.nonRootNet v hv0
    Nv.isTrivalent ∧ Nv.numVerts ≤ 2 * ctx.u ∧ Nv.numIntEdges = 0 ∧
    (∀ i a, Nv.table i a = 0 ∨ Nv.table i a = 1) := by
  unfold nonRootNet
  split_ifs with hvI
  · refine ⟨fun _ => le_rfl, by simp [internalNodeNet]; omega, rfl, fun i a => ?_⟩
    simp only [internalNodeNet]; split_ifs <;> simp
  · refine ⟨fun i => ?_, by simp [leafNodeNet], rfl, fun i a => ?_⟩
    · simp only [leafNodeNet, leafDeg]; split_ifs <;> omega
    · simp only [leafNodeNet]; split_ifs <;> simp

private lemma eval_zero_intEdges {nExt : ℕ}
    (N : TensorNet (ZMod p) nExt) (h0 : N.numIntEdges = 0) (x : Fin nExt → Bool) :
    N.eval x = ∏ v : Fin N.numVerts,
      N.table v (fun q => match N.wire v q with
        | Sum.inl e => Fin.elim0 (h0 ▸ e)
        | Sum.inr b => x b) := by
  unfold TensorNet.eval
  let : Unique (Fin N.numIntEdges → Bool) :=
    { default := fun e => Fin.elim0 (h0 ▸ e)
      uniq := fun f => funext fun e => Fin.elim0 (h0 ▸ e) }
  rw [Fintype.sum_unique]
  refine Finset.prod_congr rfl fun v _ => ?_
  congr 1; funext q
  cases hw : N.wire v q with
  | inl e => exact Fin.elim0 (h0 ▸ e)
  | inr b => rfl

private lemma internalNodeNet_eval (v : Fin ctx.H) (hv0 : v.1 ≠ 0)
    (ext : Fin (treeLocalDeg ctx.μ ctx.u v) → Bool) :
    let h := v.1 + 1
    let par (b : Fin ctx.u) : Bool := ext ⟨b.1, by simp [treeLocalDeg, hv0]; omega⟩
    let lft (b : Fin ctx.u) : Bool := ext ⟨ctx.u + b.1, by simp [treeLocalDeg, hv0]; omega⟩
    let rgt (b : Fin ctx.u) : Bool := ext ⟨2 * ctx.u + b.1, by simp [treeLocalDeg, hv0]; omega⟩
    (ctx.internalNodeNet v hv0).eval ext =
      if (∀ b : Fin ctx.u,
        let act := ctx.isActiveTreeSlot b.1
        let m := ctx.treeSlotLeaf b.1
        if act && inSubtree ctx.K (2 * h) m then par b = lft b ∧ rgt b = false
        else if act && inSubtree ctx.K (2 * h + 1) m then par b = rgt b ∧ lft b = false
        else par b = false ∧ lft b = false ∧ rgt b = false) then 1 else 0 := by
  intro h par lft rgt
  rw [eval_zero_intEdges _ rfl]
  have hterm : ∀ b : Fin ctx.u,
      (ctx.internalNodeNet v hv0).table b
        (fun q => match (ctx.internalNodeNet v hv0).wire b q with
          | Sum.inl e => Fin.elim0 e
          | Sum.inr extB => ext extB) =
      if (let act := ctx.isActiveTreeSlot b.1
          let m := ctx.treeSlotLeaf b.1
          if act && inSubtree ctx.K (2 * h) m then par b = lft b ∧ rgt b = false
          else if act && inSubtree ctx.K (2 * h + 1) m then par b = rgt b ∧ lft b = false
          else par b = false ∧ lft b = false ∧ rgt b = false) then (1 : ZMod p) else 0 := by
    intro b
    dsimp only [internalNodeNet, par, lft, rgt]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, zero_add]
    split_ifs <;> rfl
  change ∏ b : Fin ctx.u, _ = _
  rw [Finset.prod_congr rfl fun b _ => by simpa only [internalNodeNet] using hterm b]
  by_cases hc : ∀ b : Fin ctx.u,
      let act := ctx.isActiveTreeSlot b.1
      let m := ctx.treeSlotLeaf b.1
      if act && inSubtree ctx.K (2 * h) m then par b = lft b ∧ rgt b = false
      else if act && inSubtree ctx.K (2 * h + 1) m then par b = rgt b ∧ lft b = false
      else par b = false ∧ lft b = false ∧ rgt b = false
  · rw [if_pos hc]; exact Finset.prod_eq_one fun b _ => if_pos (hc b)
  · rw [if_neg hc]; push Not at hc; rcases hc with ⟨b, hb⟩
    exact Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)

private lemma leafNodeNet_eval (v : Fin ctx.H) (hv0 : v.1 ≠ 0)
    (ext : Fin (treeLocalDeg ctx.μ ctx.u v) → Bool) :
    let m := v.1 + 1 - ctx.P
    let par (b : Fin ctx.u) : Bool := ext ⟨b.1, by simp [treeLocalDeg, hv0]; omega⟩
    let outL (b : Fin ctx.u) : Bool := ext ⟨ctx.u + b.1, by simp [treeLocalDeg, hv0]; omega⟩
    let inL (b : Fin ctx.u) : Bool := ext ⟨2 * ctx.u + b.1, by simp [treeLocalDeg, hv0]; omega⟩
    (ctx.leafNodeNet v hv0).eval ext =
      if (∀ b : Fin ctx.u,
          if h : ∃ he : ctx.slotEdge b.1 < ctx.numEdges0,
              ctx.isIntra ⟨ctx.slotEdge b.1, he⟩ = false ∧
              (ctx.maskIdx ⟨ctx.slotEdge b.1, he⟩).1 = m then
            let e0 : Fin ctx.numEdges0 := ⟨ctx.slotEdge b.1, h.1⟩
            let y0 := natToBits ctx.s_exp (ctx.slotRow b.1)
            let τlo := splitLo ctx.hs_le (ctx.shift0 e0)
            if slotIsDst b.1 then
              par b = inL ⟨e0.1 * ctx.S + bitsToNat (xorVec y0 τlo),
                ctx.edgeRow_lt_u e0 _ (bitsToNat_lt _)⟩
            else
              par b = outL ⟨e0.1 * ctx.S + ctx.slotRow b.1,
                ctx.edgeRow_lt_u e0 _ (ctx.slotRow_lt b.1)⟩
          else par b = false) ∧
         (∀ b : Fin ctx.u, ctx.isActiveLoopSlot m b.1 = false → outL b = false)
      then 1 else 0 := by
  intro m par outL inL
  rw [eval_zero_intEdges _ rfl]
  let eSplit : Fin ctx.u ⊕ Fin ctx.u ≃ Fin (2 * ctx.u) :=
    { toFun := Sum.elim (fun b => ⟨b.1, by omega⟩) (fun b => ⟨ctx.u + b.1, by omega⟩)
      invFun := fun i => if h : i.1 < ctx.u then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - ctx.u, by omega⟩
      left_inv := fun s => by
        rcases s with b | b
        · simp [b.2]
        · dsimp only
          have hnot : ¬ (ctx.u + b.1 < ctx.u) := by omega
          simp [hnot]
      right_inv := fun i => by
        dsimp only
        split_ifs with h
        · rfl
        · ext; simp only [Sum.elim_inr]; omega }
  dsimp only
  let F : Fin (2 * ctx.u) → ZMod p := fun v_1 =>
    if h : v_1.1 < ctx.u then
      if hm : ctx.isMatchPar m ⟨v_1.1, h⟩ = true then
        if ext (ctx.leafWireIdx v hv0 v_1 ⟨0, by simp [leafDeg, h, hm, m]⟩) =
           ext (ctx.leafWireIdx v hv0 v_1 ⟨1, by simp [leafDeg, h, hm, m]⟩) then (1 : ZMod p) else 0
      else
        if ext (ctx.leafWireIdx v hv0 v_1 ⟨0, by simp [leafDeg, h, hm, m]⟩) = false then 1 else 0
    else
      if ha : ctx.isActiveLoopSlot m (v_1.1 - ctx.u) = true then 1
      else if ext (ctx.leafWireIdx v hv0 v_1 ⟨0, by simp [leafDeg, h, ha, m]⟩) = false then 1 else 0
  change (∏ v_1 : Fin (2 * ctx.u), F v_1) = _
  rw [← Equiv.prod_comp eSplit, Fintype.prod_sum_type]
  let P1 : Fin ctx.u → Prop := fun b =>
    if h : ∃ he : ctx.slotEdge b.1 < ctx.numEdges0,
        ctx.isIntra ⟨ctx.slotEdge b.1, he⟩ = false ∧
        (ctx.maskIdx ⟨ctx.slotEdge b.1, he⟩).1 = m then
      let e0 : Fin ctx.numEdges0 := ⟨ctx.slotEdge b.1, h.1⟩
      let y0 := natToBits ctx.s_exp (ctx.slotRow b.1)
      let τlo := splitLo ctx.hs_le (ctx.shift0 e0)
      if slotIsDst b.1 then
        par b = inL ⟨e0.1 * ctx.S + bitsToNat (xorVec y0 τlo),
          ctx.edgeRow_lt_u e0 _ (bitsToNat_lt _)⟩
      else
        par b = outL ⟨e0.1 * ctx.S + ctx.slotRow b.1,
          ctx.edgeRow_lt_u e0 _ (ctx.slotRow_lt b.1)⟩
    else par b = false
  have h1 : ∀ b : Fin ctx.u, F (eSplit (Sum.inl b)) = if P1 b then (1 : ZMod p) else 0 := by
    intro b
    have hm_iff : ctx.isMatchPar m b = true ↔
        ∃ he : ctx.slotEdge b.1 < ctx.numEdges0,
          ctx.isIntra ⟨ctx.slotEdge b.1, he⟩ = false ∧
          (ctx.maskIdx ⟨ctx.slotEdge b.1, he⟩).1 = m := by
      simp only [isMatchPar, Bool.and_eq_true, isActiveTreeSlot, treeSlotLeaf]
      split_ifs with he <;> simp [he]
    dsimp only [F, P1, eSplit, Equiv.coe_fn_mk, Sum.elim_inl]
    rw [dif_pos b.2]
    by_cases hcond : ∃ he : ctx.slotEdge b.1 < ctx.numEdges0,
        ctx.isIntra ⟨ctx.slotEdge b.1, he⟩ = false ∧
        (ctx.maskIdx ⟨ctx.slotEdge b.1, he⟩).1 = m
    · have hmt : ctx.isMatchPar m b = true := hm_iff.mpr hcond
      simp only [dif_pos hmt, dif_pos hcond]
      dsimp only [leafWireIdx, par, outL, inL, partnerSlot]
      have hmt' : ctx.isMatchPar (v.1 + 1 - ctx.P) ⟨b.1, b.2⟩ = true := hmt
      by_cases hd : slotIsDst b.1 = true
      · simp only [b.2, hmt', dite_true, ite_true, hd, hcond.1, Nat.one_ne_zero, ite_false]
      · have hdf : slotIsDst b.1 = false := Bool.eq_false_iff.mpr hd
        simp only [b.2, hmt', dite_true, ite_true, hdf, hcond.1, Nat.one_ne_zero, ite_false,
          Bool.false_eq_true]
    · have hmf : ¬ (ctx.isMatchPar m b = true) := fun ht => hcond (hm_iff.mp ht)
      simp only [dif_neg hmf, dif_neg hcond]
      dsimp only [leafWireIdx, par]
      have hmf' : ctx.isMatchPar (v.1 + 1 - ctx.P) ⟨b.1, b.2⟩ = false := Bool.eq_false_iff.mpr hmf
      simp only [b.2, dite_true, hmf', Bool.false_eq_true, ite_false]
  have h2 : ∀ b : Fin ctx.u,
      F (eSplit (Sum.inr b)) =
      if (ctx.isActiveLoopSlot m b.1 = false → outL b = false) then (1 : ZMod p) else 0 := by
    intro b
    have hnot : ¬ (ctx.u + b.1 < ctx.u) := by omega
    dsimp only [F, eSplit, Equiv.coe_fn_mk, Sum.elim_inr, leafWireIdx, outL]
    rw [dif_neg hnot]
    simp only [Nat.add_sub_cancel_left]
    cases ha : ctx.isActiveLoopSlot m b.1 <;> simp
  have hprod1 : (∏ b : Fin ctx.u, F (eSplit (Sum.inl b))) =
      if (∀ b : Fin ctx.u, P1 b) then 1 else 0 := by
    rw [Finset.prod_congr rfl fun b _ => h1 b]
    by_cases hc : ∀ b : Fin ctx.u, P1 b
    · rw [if_pos hc]; exact Finset.prod_eq_one fun b _ => if_pos (hc b)
    · rw [if_neg hc]; push Not at hc; rcases hc with ⟨b, hb⟩
      exact Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)
  have hprod2 : (∏ b : Fin ctx.u, F (eSplit (Sum.inr b))) =
      if (∀ b : Fin ctx.u, ctx.isActiveLoopSlot m b.1 = false → outL b = false) then 1 else 0 := by
    rw [Finset.prod_congr rfl fun b _ => h2 b]
    by_cases hc : ∀ b : Fin ctx.u, ctx.isActiveLoopSlot m b.1 = false → outL b = false
    · rw [if_pos hc]; exact Finset.prod_eq_one fun b _ => if_pos (hc b)
    · rw [if_neg hc]; push Not at hc; rcases hc with ⟨b, hb⟩
      exact Finset.prod_eq_zero (Finset.mem_univ b) (if_neg (fun h => hb.2 (h hb.1)))
  rw [hprod1, hprod2]
  change (if ∀ b : Fin ctx.u, P1 b then (1 : ZMod p) else 0) *
      (if ∀ b : Fin ctx.u, ctx.isActiveLoopSlot m b.1 = false → outL b = false then 1 else 0) =
    if (∀ b : Fin ctx.u, P1 b) ∧ (∀ b : Fin ctx.u, ctx.isActiveLoopSlot m b.1 = false → outL b = false)
    then 1 else 0
  split_ifs <;> simp_all

/-! ## Section 5: Root trivalent template -/

private def rootVertPos (i : Fin (ctx.S * ctx.numPos0)) : Fin ctx.numPos0 :=
  ⟨i.1 % ctx.numPos0, Nat.mod_lt _ (by
    by_contra h0; have hn : ctx.numPos0 = 0 := by omega
    have hi : i.1 < ctx.S * 0 := hn ▸ i.2; omega)⟩

private def rootVertRow (i : Fin (ctx.S * ctx.numPos0)) : Fin ctx.S :=
  ⟨i.1 / ctx.numPos0, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.2 (mul_comm _ _))⟩

private def rootVertMk (y : Fin ctx.S) (v0 : Fin ctx.numPos0) : Fin (ctx.S * ctx.numPos0) :=
  ⟨y.1 * ctx.numPos0 + v0.1, by
    have hle : (y.1 + 1) * ctx.numPos0 ≤ ctx.S * ctx.numPos0 := Nat.mul_le_mul_right _ y.2
    have hv := v0.2; nlinarith⟩

private lemma rootVertRow_mk (y : Fin ctx.S) (v0 : Fin ctx.numPos0) :
    ctx.rootVertRow (ctx.rootVertMk y v0) = y := by
  ext
  simp only [rootVertRow, rootVertMk]
  have hpos : 0 < ctx.numPos0 := Nat.pos_of_ne_zero (by intro h; have hv := v0.2; omega)
  rw [mul_comm y.1 ctx.numPos0, Nat.mul_add_div hpos, Nat.div_eq_of_lt v0.2, add_zero]

private lemma rootVertPos_mk (y : Fin ctx.S) (v0 : Fin ctx.numPos0) :
    ctx.rootVertPos (ctx.rootVertMk y v0) = v0 := by
  ext
  simp only [rootVertPos, rootVertMk]
  rw [mul_comm y.1 ctx.numPos0, Nat.mul_add_mod, Nat.mod_eq_of_lt v0.2]

private abbrev intraSub := { e : Fin ctx.numEdges0 // ctx.isIntra e = true }
private abbrev interSub := { e : Fin ctx.numEdges0 // ctx.isIntra e = false }
private def numIntra : ℕ := Fintype.card ctx.intraSub
private def intraEquiv : ctx.intraSub ≃ Fin ctx.numIntra := Fintype.equivFin ctx.intraSub

private lemma numIntra_le : ctx.numIntra ≤ ctx.numEdges0 := by
  calc ctx.numIntra = Fintype.card ctx.intraSub := rfl
    _ ≤ Fintype.card (Fin ctx.numEdges0) := Fintype.card_subtype_le _
    _ = ctx.numEdges0 := Fintype.card_fin _

private abbrev v0 : Fin ctx.H := ⟨0, ctx.hH_pos⟩
private abbrev nV_r : ℕ := ctx.S * ctx.numPos0
private abbrev nE_r : ℕ := ctx.S * ctx.numIntra
private abbrev deg_r (i : Fin ctx.nV_r) : ℕ := ctx.localDeg0 (ctx.rootVertPos i)

private def wire_r (i : Fin ctx.nV_r) (q : Fin (ctx.deg_r i)) :
    Fin ctx.nE_r ⊕ Fin (treeLocalDeg ctx.μ ctx.u ctx.v0) :=
  let v_tr := ctx.rootVertPos i
  let y_idx := ctx.rootVertRow i
  let info := ctx.localPort0 v_tr q
  let e0 := info.1
  let side := info.2.2
  if hintra : ctx.isIntra e0 = true then
    let y_bits := natToBits ctx.s_exp y_idx.1
    let y_eff : Fin ctx.S :=
      if side then ⟨bitsToNat (xorVec y_bits (splitLo ctx.hs_le (ctx.shift0 e0))), bitsToNat_lt _⟩
      else y_idx
    Sum.inl (finProdFinEquiv (y_eff, ctx.intraEquiv ⟨e0, hintra⟩))
  else
    let m := (ctx.maskIdx e0).1
    let baseSlot : ℕ := 2 * (e0.1 * ctx.S + y_idx.1) + (if side then 1 else 0)
    have hbase_lt : baseSlot < ctx.u := ctx.baseSlot_lt_u e0 y_idx.1 y_idx.2 side
    if inSubtree ctx.K 2 m then
      Sum.inr ⟨baseSlot, by simp [treeLocalDeg, v0]; omega⟩
    else
      Sum.inr ⟨ctx.u + baseSlot, by simp [treeLocalDeg, v0]; omega⟩

private lemma wire_r_int_deg (e : Fin ctx.nE_r) :
    (Finset.univ.filter fun vp : Σ i : Fin ctx.nV_r, Fin (ctx.deg_r i) =>
      ctx.wire_r vp.1 vp.2 = Sum.inl e).card ≤ 2 := by
  let S_e := Finset.univ.filter fun vp : Σ i : Fin ctx.nV_r, Fin (ctx.deg_r i) =>
    ctx.wire_r vp.1 vp.2 = Sum.inl e
  have hinj : Set.InjOn (fun vp : Σ i : Fin ctx.nV_r, Fin (ctx.deg_r i) =>
      (ctx.localPort0 (ctx.rootVertPos vp.1) vp.2).2.2) (S_e : Set _) := by
    intro vp₁ h₁ vp₂ h₂ hside
    have hw₁ := (Finset.mem_filter.mp h₁).2
    have hw₂ := (Finset.mem_filter.mp h₂).2
    unfold wire_r at hw₁ hw₂; dsimp only at hw₁ hw₂
    by_cases hi₁ : ctx.isIntra (ctx.localPort0 (ctx.rootVertPos vp₁.1) vp₁.2).1 = true
    swap
    · rw [dif_neg hi₁] at hw₁
      by_cases hs : inSubtree ctx.K 2 (ctx.maskIdx (ctx.localPort0 (ctx.rootVertPos vp₁.1) vp₁.2).1).1 = true <;>
        simp only [hs, ite_true, ite_false] at hw₁ <;> cases hw₁
    by_cases hi₂ : ctx.isIntra (ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2).1 = true
    swap
    · rw [dif_neg hi₂] at hw₂
      by_cases hs : inSubtree ctx.K 2 (ctx.maskIdx (ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2).1).1 = true <;>
        simp only [hs, ite_true, ite_false] at hw₂ <;> cases hw₂
    simp only [hi₁, hi₂, dite_true] at hw₁ hw₂
    have heq := finProdFinEquiv.injective (Sum.inl.inj (hw₁.trans hw₂.symm))
    have he_eq : (ctx.localPort0 (ctx.rootVertPos vp₁.1) vp₁.2).1 =
        (ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2).1 :=
      congrArg Subtype.val (ctx.intraEquiv.injective (congrArg Prod.snd heq))
    have hinfo_eq : ctx.localPort0 (ctx.rootVertPos vp₁.1) vp₁.2 =
        ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2 := by
      cases hlp₁ : ctx.localPort0 (ctx.rootVertPos vp₁.1) vp₁.2 with
      | mk e₁ p₁ =>
        cases hlp₂ : ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2 with
        | mk e₂ p₂ =>
          have he' : e₁ = e₂ := by simpa [hlp₁, hlp₂] using he_eq
          have hs' : p₁.2 = p₂.2 := by simpa [hlp₁, hlp₂] using hside
          rcases p₁ with ⟨b₁, s₁⟩; rcases p₂ with ⟨b₂, s₂⟩
          dsimp only at hs'; subst he'; subst hs'
          congr 1; congr 1; exact Subsingleton.elim b₁ b₂
    have hvp_pos := @ctx.hlocalPort0_inj ⟨ctx.rootVertPos vp₁.1, vp₁.2⟩ ⟨ctx.rootVertPos vp₂.1, vp₂.2⟩ hinfo_eq
    have hy_eq : ctx.rootVertRow vp₁.1 = ctx.rootVertRow vp₂.1 := by
      have hy_eff := congrArg Prod.fst heq
      dsimp only at hside hy_eff
      rw [hside] at hy_eff
      cases hs : (ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2).2.2
      · simpa [hs] using hy_eff
      · simp only [hs, ite_true, Fin.ext_iff] at hy_eff
        have hsh : splitLo ctx.hs_le (ctx.shift0 (ctx.localPort0 (ctx.rootVertPos vp₁.1) vp₁.2).1) =
            splitLo ctx.hs_le (ctx.shift0 (ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2).1) := by rw [he_eq]
        rw [hsh] at hy_eff
        have hnb := congrArg (natToBits ctx.s_exp) hy_eff
        rw [natToBits_bitsToNat, natToBits_bitsToNat] at hnb
        have hnb' : natToBits ctx.s_exp (ctx.rootVertRow vp₁.1).1 =
            natToBits ctx.s_exp (ctx.rootVertRow vp₂.1).1 := by
          funext j; have hj := congrFun hnb j; simp only [xorVec] at hj
          cases h_a : natToBits ctx.s_exp (ctx.rootVertRow vp₁.1).1 j <;>
            cases h_b : natToBits ctx.s_exp (ctx.rootVertRow vp₂.1).1 j <;>
            cases h_c : splitLo ctx.hs_le (ctx.shift0 (ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2).1) j <;>
            simp [h_a, h_b, h_c] at hj ⊢
        ext
        have := congrArg bitsToNat hnb'
        rw [bitsToNat_natToBits (ctx.rootVertRow vp₁.1).2,
            bitsToNat_natToBits (ctx.rootVertRow vp₂.1).2] at this
        exact this
    have hi_eq : vp₁.1 = vp₂.1 := by
      ext
      have h1 := Nat.div_add_mod vp₁.1.1 ctx.numPos0
      have h2 := Nat.div_add_mod vp₂.1.1 ctx.numPos0
      have hp := congrArg (fun x => x.1.1) hvp_pos
      have hr := congrArg Fin.val hy_eq
      simp only [rootVertPos, rootVertRow] at hp hr
      nlinarith
    rcases vp₁ with ⟨i₁, q₁⟩; rcases vp₂ with ⟨i₂, q₂⟩
    dsimp only at hi_eq hvp_pos; subst hi_eq
    congr 1; exact eq_of_heq (Sigma.mk.inj hvp_pos).2
  calc S_e.card = (S_e.image (fun vp => (ctx.localPort0 (ctx.rootVertPos vp.1) vp.2).2.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 := by decide

private lemma wire_r_ext_deg (b : Fin (treeLocalDeg ctx.μ ctx.u ctx.v0)) :
    (Finset.univ.filter fun vp : Σ i : Fin ctx.nV_r, Fin (ctx.deg_r i) =>
      ctx.wire_r vp.1 vp.2 = Sum.inr b).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro vp₁ h₁ vp₂ h₂
  have hw₁ := (Finset.mem_filter.mp h₁).2
  have hw₂ := (Finset.mem_filter.mp h₂).2
  have hbase_eq :
      2 * ((ctx.localPort0 (ctx.rootVertPos vp₁.1) vp₁.2).1.1 * ctx.S + (ctx.rootVertRow vp₁.1).1) +
        (if (ctx.localPort0 (ctx.rootVertPos vp₁.1) vp₁.2).2.2 then 1 else 0) =
      2 * ((ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2).1.1 * ctx.S + (ctx.rootVertRow vp₂.1).1) +
        (if (ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2).2.2 then 1 else 0) := by
    unfold wire_r at hw₁ hw₂; dsimp only at hw₁ hw₂
    have hb₁ := ctx.baseSlot_lt_u (ctx.localPort0 (ctx.rootVertPos vp₁.1) vp₁.2).1
      (ctx.rootVertRow vp₁.1).1 (ctx.rootVertRow vp₁.1).2 (ctx.localPort0 (ctx.rootVertPos vp₁.1) vp₁.2).2.2
    have hb₂ := ctx.baseSlot_lt_u (ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2).1
      (ctx.rootVertRow vp₂.1).1 (ctx.rootVertRow vp₂.1).2 (ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2).2.2
    by_cases hi₁ : ctx.isIntra (ctx.localPort0 (ctx.rootVertPos vp₁.1) vp₁.2).1 = true
    · simp [hi₁] at hw₁
    by_cases hi₂ : ctx.isIntra (ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2).1 = true
    · simp [hi₂] at hw₂
    simp only [hi₁, hi₂, dite_false] at hw₁ hw₂
    by_cases hs₁ : inSubtree ctx.K 2 (ctx.maskIdx (ctx.localPort0 (ctx.rootVertPos vp₁.1) vp₁.2).1).1 = true <;>
      by_cases hs₂ : inSubtree ctx.K 2 (ctx.maskIdx (ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2).1).1 = true <;>
      simp only [hs₁, hs₂, ite_true, ite_false] at hw₁ hw₂
    all_goals
      have hval := congrArg Fin.val (Sum.inr.inj (hw₁.trans hw₂.symm))
      dsimp only at hval
      omega
  set e₁ := (ctx.localPort0 (ctx.rootVertPos vp₁.1) vp₁.2).1
  set e₂ := (ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2).1
  set s₁ := (ctx.localPort0 (ctx.rootVertPos vp₁.1) vp₁.2).2.2
  set s₂ := (ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2).2.2
  set y₁ := ctx.rootVertRow vp₁.1
  set y₂ := ctx.rootVertRow vp₂.1
  have hs_eq : s₁ = s₂ := by
    have hmod := congrArg (· % 2) hbase_eq
    change (2 * (e₁.1 * ctx.S + y₁.1) + (if s₁ = true then 1 else 0)) % 2 =
      (2 * (e₂.1 * ctx.S + y₂.1) + (if s₂ = true then 1 else 0)) % 2 at hmod
    cases hs1 : s₁ <;> cases hs2 : s₂ <;> simp [hs1, hs2] at hmod ⊢
  have hpair : e₁.1 * ctx.S + y₁.1 = e₂.1 * ctx.S + y₂.1 := by rw [hs_eq] at hbase_eq; omega
  have he_eq : e₁ = e₂ := by
    ext
    have hd1 : (e₁.1 * ctx.S + y₁.1) / ctx.S = e₁.1 := by
      rw [mul_comm _ ctx.S, Nat.mul_add_div ctx.hS_pos, Nat.div_eq_of_lt y₁.2, add_zero]
    have hd2 : (e₂.1 * ctx.S + y₂.1) / ctx.S = e₂.1 := by
      rw [mul_comm _ ctx.S, Nat.mul_add_div ctx.hS_pos, Nat.div_eq_of_lt y₂.2, add_zero]
    rw [← hd1, ← hd2, hpair]
  have hy_eq : y₁ = y₂ := by ext; rw [he_eq] at hpair; omega
  have hinfo_eq : ctx.localPort0 (ctx.rootVertPos vp₁.1) vp₁.2 =
      ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2 := by
    cases hlp₁ : ctx.localPort0 (ctx.rootVertPos vp₁.1) vp₁.2 with
    | mk ea pa =>
      cases hlp₂ : ctx.localPort0 (ctx.rootVertPos vp₂.1) vp₂.2 with
      | mk eb pb =>
        have hea : ea = eb := by simpa [e₁, e₂, hlp₁, hlp₂] using he_eq
        have hsa : pa.2 = pb.2 := by simpa [s₁, s₂, hlp₁, hlp₂] using hs_eq
        rcases pa with ⟨ba, sa⟩; rcases pb with ⟨bb, sb⟩
        dsimp only at hsa; subst hea; subst hsa
        congr 1; congr 1; exact Subsingleton.elim ba bb
  have hvp_pos := @ctx.hlocalPort0_inj ⟨ctx.rootVertPos vp₁.1, vp₁.2⟩ ⟨ctx.rootVertPos vp₂.1, vp₂.2⟩ hinfo_eq
  have hi_eq : vp₁.1 = vp₂.1 := by
    ext
    have h1 := Nat.div_add_mod vp₁.1.1 ctx.numPos0
    have h2 := Nat.div_add_mod vp₂.1.1 ctx.numPos0
    have hp := congrArg (fun x => x.1.1) hvp_pos
    have hr := congrArg Fin.val hy_eq
    simp only [rootVertPos, rootVertRow, y₁, y₂] at hp hr
    nlinarith
  rcases vp₁ with ⟨i₁, q₁⟩; rcases vp₂ with ⟨i₂, q₂⟩
  dsimp only at hi_eq hvp_pos; subst hi_eq
  congr 1; exact eq_of_heq (Sigma.mk.inj hvp_pos).2

private def rootNet
    (tab0 : ∀ v : Fin ctx.numPos0, (Fin ctx.ν → Bool) → (Fin (ctx.localDeg0 v) → Bool) → ZMod p)
    (x_hi : Fin ctx.μ → Bool) :
    TensorNet (ZMod p) (treeLocalDeg ctx.μ ctx.u ctx.v0) :=
  { numVerts := ctx.nV_r
    numIntEdges := ctx.nE_r
    deg := ctx.deg_r
    wire := ctx.wire_r
    int_deg_le_two := ctx.wire_r_int_deg
    ext_deg_le_one := ctx.wire_r_ext_deg
    table := fun i a =>
      tab0 (ctx.rootVertPos i) (mergeBits ctx.hs_le (natToBits ctx.s_exp (ctx.rootVertRow i).1) x_hi) a }

private def bktTable
    (tab0 : ∀ v : Fin ctx.numPos0, (Fin ctx.ν → Bool) → (Fin (ctx.localDeg0 v) → Bool) → ZMod p) :
    ∀ v : Fin ctx.H, (Fin ctx.μ → Bool) → (Fin (treeLocalDeg ctx.μ ctx.u v) → Bool) → ZMod p :=
  fun v x_hi =>
    if hv0 : v.1 = 0 then
      have hveq : v = ctx.v0 := Fin.ext hv0
      hveq ▸ (ctx.rootNet tab0 x_hi).eval
    else
      (ctx.nonRootNet v hv0).eval

/-! ## Section 6: Exact value preservation (split into 3 small lemmas) -/

private abbrev InterAssign := ctx.interSub → (Fin ctx.μ → Bool) → (Fin ctx.s_exp → Bool) → Bool
private abbrev FullAssign := (e : Fin ctx.E) → (Fin ctx.μ → Bool) → Fin ctx.u → Bool

private def buildAssign (interA : ctx.InterAssign) : ctx.FullAssign := fun e x_hi b =>
  if _ : e.1 < 2 * ctx.P - 2 then
    let h := e.1 + 2
    if hslot : ctx.slotEdge b.1 < ctx.numEdges0 then
      let e0 : Fin ctx.numEdges0 := ⟨ctx.slotEdge b.1, hslot⟩
      if hint : ctx.isIntra e0 = false then
        if inSubtree ctx.K h (ctx.maskIdx e0).1 then
          let y_bits := natToBits ctx.s_exp (ctx.slotRow b.1)
          if slotIsDst b.1 then
            interA ⟨e0, hint⟩ (xorVec x_hi (splitHi (s_exp := ctx.s_exp) (ctx.shift0 e0)))
              (xorVec y_bits (splitLo ctx.hs_le (ctx.shift0 e0)))
          else
            interA ⟨e0, hint⟩ x_hi y_bits
        else false
      else false
    else false
  else
    let m := e.1 - (2 * ctx.P - 2)
    if hloop : ctx.loopEdge b.1 < ctx.numEdges0 then
      let e0 : Fin ctx.numEdges0 := ⟨ctx.loopEdge b.1, hloop⟩
      if hint : ctx.isIntra e0 = false then
        if (ctx.maskIdx e0).1 = m then
          interA ⟨e0, hint⟩ x_hi (natToBits ctx.s_exp (ctx.loopRow b.1))
        else false
      else false
    else false

private def extractInter (assign : ctx.FullAssign) : ctx.InterAssign := fun e x_hi y =>
  let m := (ctx.maskIdx e.1).1
  have hm_lt : m < ctx.P := (ctx.maskIdx e.1).2
  assign ⟨(2 * ctx.P - 2) + m, by change (2 * ctx.P - 2) + m < 3 * ctx.P - 2; have := ctx.hP_ge2; omega⟩ x_hi
    ⟨e.1.1 * ctx.S + bitsToNat y, ctx.edgeRow_lt_u e.1 _ (bitsToNat_lt y)⟩

private lemma extractInter_buildAssign (interA : ctx.InterAssign) :
    ctx.extractInter (ctx.buildAssign interA) = interA := by
  funext e x_hi y
  dsimp only [extractInter, buildAssign]
  have hnot : ¬ ((2 * ctx.P - 2) + (ctx.maskIdx e.1).1 < 2 * ctx.P - 2) := by omega
  have hle_eq : ctx.loopEdge (e.1.1 * ctx.S + bitsToNat y) = e.1.1 := by
    unfold loopEdge
    rw [mul_comm e.1.1 ctx.S, Nat.mul_add_div ctx.hS_pos, Nat.div_eq_of_lt (bitsToNat_lt y), add_zero]
  have hlr_eq : ctx.loopRow (e.1.1 * ctx.S + bitsToNat y) = bitsToNat y := by
    unfold loopRow
    rw [mul_comm e.1.1 ctx.S, Nat.mul_add_mod, Nat.mod_eq_of_lt (bitsToNat_lt y)]
  simp only [hnot, dite_false, Nat.add_sub_cancel_left, hle_eq, e.1.2, dite_true,
    e.2, ite_true, hlr_eq, natToBits_bitsToNat]

private def nonRootCond (assign : ctx.FullAssign) (v : Fin ctx.H) (hv0 : v.1 ≠ 0)
    (x_hi : Fin ctx.μ → Bool) : Prop :=
  if _ : v.1 < ctx.P - 1 then
    let h := v.1 + 1
    let ePar : Fin ctx.E := ⟨v.1 - 1, by change v.1 - 1 < 3 * ctx.P - 2; have := ctx.hP_ge2; omega⟩
    let eL : Fin ctx.E := ⟨2 * v.1, by change 2 * v.1 < 3 * ctx.P - 2; have := ctx.hP_ge2; omega⟩
    let eR : Fin ctx.E := ⟨2 * v.1 + 1, by change 2 * v.1 + 1 < 3 * ctx.P - 2; have := ctx.hP_ge2; omega⟩
    ∀ b : Fin ctx.u,
      let act := ctx.isActiveTreeSlot b.1
      let m := ctx.treeSlotLeaf b.1
      if act && inSubtree ctx.K (2 * h) m then
        assign ePar x_hi b = assign eL x_hi b ∧ assign eR x_hi b = false
      else if act && inSubtree ctx.K (2 * h + 1) m then
        assign ePar x_hi b = assign eR x_hi b ∧ assign eL x_hi b = false
      else
        assign ePar x_hi b = false ∧ assign eL x_hi b = false ∧ assign eR x_hi b = false
  else
    let m := v.1 + 1 - ctx.P
    let ePar : Fin ctx.E := ⟨v.1 - 1, by
      have hv : v.1 < 2 * ctx.P - 1 := v.2; change v.1 - 1 < 3 * ctx.P - 2; have := ctx.hP_ge2; omega⟩
    let eLoop : Fin ctx.E := ⟨(2 * ctx.P - 2) + m, by
      have hv : v.1 < 2 * ctx.P - 1 := v.2; change (2 * ctx.P - 2) + m < 3 * ctx.P - 2; have := ctx.hP_ge2; omega⟩
    (∀ b : Fin ctx.u,
      if hc : ∃ he : ctx.slotEdge b.1 < ctx.numEdges0,
          ctx.isIntra ⟨ctx.slotEdge b.1, he⟩ = false ∧
          (ctx.maskIdx ⟨ctx.slotEdge b.1, he⟩).1 = m then
        let e0 : Fin ctx.numEdges0 := ⟨ctx.slotEdge b.1, hc.1⟩
        let y0 := natToBits ctx.s_exp (ctx.slotRow b.1)
        let τlo := splitLo ctx.hs_le (ctx.shift0 e0)
        if slotIsDst b.1 then
          assign ePar x_hi b = assign eLoop (xorVec x_hi (leafShift ctx.μ ⟨m, by change v.1 + 1 - ctx.P < ctx.P; have hv : v.1 < 2 * ctx.P - 1 := v.2; have := ctx.hP_ge2; omega⟩))
            ⟨e0.1 * ctx.S + bitsToNat (xorVec y0 τlo), ctx.edgeRow_lt_u e0 _ (bitsToNat_lt _)⟩
        else
          assign ePar x_hi b = assign eLoop x_hi
            ⟨e0.1 * ctx.S + ctx.slotRow b.1, ctx.edgeRow_lt_u e0 _ (ctx.slotRow_lt b.1)⟩
      else assign ePar x_hi b = false) ∧
    (∀ b : Fin ctx.u, ctx.isActiveLoopSlot m b.1 = false → assign eLoop x_hi b = false)

private lemma nonRootNet_eval_at (assign : ctx.FullAssign) (v : Fin ctx.H) (hv0 : v.1 ≠ 0)
    (x_hi : Fin ctx.μ → Bool) :
    (ctx.nonRootNet v hv0).eval (fun p' =>
      let info := treeLocalPort ctx.μ ctx.u v p'
      let bx := if info.2.2 then xorVec x_hi (treeShift ctx.μ info.1) else x_hi
      assign info.1 bx info.2.1) =
    if ctx.nonRootCond assign v hv0 x_hi then 1 else 0 := by
  have hP := ctx.hP_ge2
  have hv_lt : v.1 < 2 * ctx.P - 1 := v.2
  unfold nonRootNet nonRootCond
  by_cases hvI : v.1 < ctx.P - 1
  · simp only [hvI, dite_true, ite_true]
    rw [ctx.internalNodeNet_eval v hv0]; dsimp only
    refine if_congr ?_ rfl rfl
    refine forall_congr' fun b => ?_
    have hpar : (let info := treeLocalPort ctx.μ ctx.u v ⟨b.1, by simp [treeLocalDeg, hv0]; omega⟩
        assign info.1 (if info.2.2 then xorVec x_hi (treeShift ctx.μ info.1) else x_hi) info.2.1) =
        assign ⟨v.1 - 1, by change v.1 - 1 < 3 * ctx.P - 2; omega⟩ x_hi b := by
      simp only [treeLocalPort, hv0, hvI, b.2, dite_false, dite_true, treeShift]
      have hlt : v.1 - 1 < 2 * ctx.P - 2 := by omega
      simp only [hlt, dite_true, ite_true]
      have hxor : xorVec x_hi (fun _ => false) = x_hi := by funext j; simp [xorVec]
      rw [hxor]
    have hlft : (let info := treeLocalPort ctx.μ ctx.u v ⟨ctx.u + b.1, by simp [treeLocalDeg, hv0]; omega⟩
        assign info.1 (if info.2.2 then xorVec x_hi (treeShift ctx.μ info.1) else x_hi) info.2.1) =
        assign ⟨2 * v.1, by change 2 * v.1 < 3 * ctx.P - 2; omega⟩ x_hi b := by
      have h1 : ¬ (ctx.u + b.1 < ctx.u) := by omega
      have h2 : ctx.u + b.1 < 2 * ctx.u := by omega
      simp only [treeLocalPort, hv0, hvI, h1, h2, dite_false, dite_true,
        Bool.false_eq_true, ite_false, Nat.add_sub_cancel_left]
    have hrgt : (let info := treeLocalPort ctx.μ ctx.u v ⟨2 * ctx.u + b.1, by simp [treeLocalDeg, hv0]; omega⟩
        assign info.1 (if info.2.2 then xorVec x_hi (treeShift ctx.μ info.1) else x_hi) info.2.1) =
        assign ⟨2 * v.1 + 1, by change 2 * v.1 + 1 < 3 * ctx.P - 2; omega⟩ x_hi b := by
      have h1 : ¬ (2 * ctx.u + b.1 < ctx.u) := by omega
      have h2 : ¬ (2 * ctx.u + b.1 < 2 * ctx.u) := by omega
      simp only [treeLocalPort, hv0, hvI, h1, h2, dite_false, dite_true,
        Bool.false_eq_true, ite_false, Nat.add_sub_cancel_left]
    dsimp only at hpar hlft hrgt ⊢
    simp only [hpar, hlft, hrgt]
  · simp only [hvI, dite_false, ite_false]
    rw [ctx.leafNodeNet_eval v hv0]; dsimp only
    refine if_congr ?_ rfl rfl
    have hpar : ∀ b : Fin ctx.u,
        (let info := treeLocalPort ctx.μ ctx.u v ⟨b.1, by simp [treeLocalDeg, hv0]; omega⟩
         assign info.1 (if info.2.2 then xorVec x_hi (treeShift ctx.μ info.1) else x_hi) info.2.1) =
        assign ⟨v.1 - 1, by change v.1 - 1 < 3 * ctx.P - 2; omega⟩ x_hi b := fun b => by
      simp only [treeLocalPort, hv0, hvI, b.2, dite_false, dite_true, treeShift]
      have hlt : v.1 - 1 < 2 * ctx.P - 2 := by omega
      simp only [hlt, dite_true, ite_true]
      have hxor : xorVec x_hi (fun _ => false) = x_hi := by funext j; simp [xorVec]
      rw [hxor]
    have hout : ∀ (k : ℕ) (hk : k < ctx.u),
        (let info := treeLocalPort ctx.μ ctx.u v ⟨ctx.u + k, by simp [treeLocalDeg, hv0]; omega⟩
         assign info.1 (if info.2.2 then xorVec x_hi (treeShift ctx.μ info.1) else x_hi) info.2.1) =
        assign ⟨(2 * ctx.P - 2) + (v.1 + 1 - ctx.P), by change (2 * ctx.P - 2) + (v.1 + 1 - ctx.P) < 3 * ctx.P - 2; omega⟩ x_hi ⟨k, hk⟩ := fun k hk => by
      have h1 : ¬ (ctx.u + k < ctx.u) := by omega
      have h2 : ctx.u + k < 2 * ctx.u := by omega
      simp only [treeLocalPort, hv0, hvI, h1, h2, dite_false, dite_true,
        Bool.false_eq_true, ite_false, Nat.add_sub_cancel_left]
    have hin : ∀ (k : ℕ) (hk : k < ctx.u),
        (let info := treeLocalPort ctx.μ ctx.u v ⟨2 * ctx.u + k, by simp [treeLocalDeg, hv0]; omega⟩
         assign info.1 (if info.2.2 then xorVec x_hi (treeShift ctx.μ info.1) else x_hi) info.2.1) =
        assign ⟨(2 * ctx.P - 2) + (v.1 + 1 - ctx.P), by change (2 * ctx.P - 2) + (v.1 + 1 - ctx.P) < 3 * ctx.P - 2; omega⟩
          (xorVec x_hi (leafShift ctx.μ ⟨v.1 + 1 - ctx.P, by change v.1 + 1 - ctx.P < ctx.P; omega⟩)) ⟨k, hk⟩ := fun k hk => by
      have h1 : ¬ (2 * ctx.u + k < ctx.u) := by omega
      have h2 : ¬ (2 * ctx.u + k < 2 * ctx.u) := by omega
      have hnot : ¬ ((2 * ctx.P - 2) + (v.1 + 1 - ctx.P) < 2 * ctx.P - 2) := by omega
      simp only [treeLocalPort, hv0, hvI, h1, h2, dite_false, ite_true, treeShift, hnot,
        Nat.add_sub_cancel_left]
    dsimp only at hpar hout hin ⊢
    constructor
    · intro ⟨hA, hB⟩
      refine ⟨fun b => ?_, fun b hb => by rw [← hout b.1 b.2]; exact hB b hb⟩
      have hAb := hA b
      by_cases hc : ∃ he : ctx.slotEdge b.1 < ctx.numEdges0,
          ctx.isIntra ⟨ctx.slotEdge b.1, he⟩ = false ∧
          (ctx.maskIdx ⟨ctx.slotEdge b.1, he⟩).1 = v.1 + 1 - ctx.P
      · simp only [hc, dite_true] at hAb ⊢
        by_cases hd : slotIsDst b.1 = true
        · simp only [hd, ite_true] at hAb ⊢
          rw [hpar b, hin _ (ctx.edgeRow_lt_u ⟨ctx.slotEdge b.1, hc.1⟩ _ (bitsToNat_lt _))] at hAb
          exact hAb
        · have hdf : slotIsDst b.1 = false := Bool.eq_false_iff.mpr hd
          simp only [hdf, Bool.false_eq_true, ite_false] at hAb ⊢
          rw [hpar b, hout _ (ctx.edgeRow_lt_u ⟨ctx.slotEdge b.1, hc.1⟩ _ (ctx.slotRow_lt b.1))] at hAb
          exact hAb
      · simp only [hc, dite_false] at hAb ⊢
        rw [hpar b] at hAb; exact hAb
    · intro ⟨hA, hB⟩
      refine ⟨fun b => ?_, fun b hb => by rw [hout b.1 b.2]; exact hB b hb⟩
      have hAb := hA b
      by_cases hc : ∃ he : ctx.slotEdge b.1 < ctx.numEdges0,
          ctx.isIntra ⟨ctx.slotEdge b.1, he⟩ = false ∧
          (ctx.maskIdx ⟨ctx.slotEdge b.1, he⟩).1 = v.1 + 1 - ctx.P
      · simp only [hc, dite_true] at hAb ⊢
        by_cases hd : slotIsDst b.1 = true
        · simp only [hd, ite_true] at hAb ⊢
          rw [hpar b, hin _ (ctx.edgeRow_lt_u ⟨ctx.slotEdge b.1, hc.1⟩ _ (bitsToNat_lt _))]
          exact hAb
        · have hdf : slotIsDst b.1 = false := Bool.eq_false_iff.mpr hd
          simp only [hdf, Bool.false_eq_true, ite_false] at hAb ⊢
          rw [hpar b, hout _ (ctx.edgeRow_lt_u ⟨ctx.slotEdge b.1, hc.1⟩ _ (ctx.slotRow_lt b.1))]
          exact hAb
      · simp only [hc, dite_false] at hAb ⊢
        rw [hpar b]; exact hAb

private lemma allValid_iff_buildAssign (assign : ctx.FullAssign) :
    (∀ (v : Fin ctx.H) (hv0 : v.1 ≠ 0) (x_hi : Fin ctx.μ → Bool), ctx.nonRootCond assign v hv0 x_hi) ↔
    assign = ctx.buildAssign (ctx.extractInter assign) := by
  have hP := ctx.hP_ge2
  constructor
  · intro hall
    funext e x_hi b
    by_cases he : e.1 < 2 * ctx.P - 2
    · have htree_eq : ∀ (d h : ℕ) (hh2 : 2 ≤ h) (hh2P : h < 2 * ctx.P), 2 * ctx.P - h ≤ d →
          assign ⟨h - 2, by change h - 2 < 3 * ctx.P - 2; omega⟩ x_hi b =
            ctx.buildAssign (ctx.extractInter assign) ⟨h - 2, by change h - 2 < 3 * ctx.P - 2; omega⟩ x_hi b := by
        intro d; induction d with
        | zero => intro h _ hh2P hle; omega
        | succ d ih =>
          intro h hh2 hh2P hle
          set v : Fin ctx.H := ⟨h - 1, by change h - 1 < 2 * ctx.P - 1; omega⟩
          have hv0 : v.1 ≠ 0 := by simp [v]; omega
          have hspec := hall v hv0 x_hi
          unfold nonRootCond at hspec
          by_cases hvI : v.1 < ctx.P - 1
          · rw [dif_pos hvI] at hspec
            have hspec_b := hspec b
            have hv1 : v.1 - 1 = h - 2 := by simp [v]; omega
            have hvL : 2 * v.1 = 2 * h - 2 := by simp [v]; omega
            have hvR : 2 * v.1 + 1 = 2 * h - 1 := by simp [v]; omega
            have hvH : v.1 + 1 = h := by simp [v]; omega
            have hh_ltP : h < ctx.P := by simp [v] at hvI; omega
            have ihL := ih (2 * h) (by omega) (by omega) (by omega)
            have ihR := ih (2 * h + 1) (by omega) (by omega) (by omega)
            have heR' : (⟨2 * h + 1 - 2, by change 2 * h + 1 - 2 < 3 * ctx.P - 2; omega⟩ : Fin ctx.E) =
                ⟨2 * h - 1, by change 2 * h - 1 < 3 * ctx.P - 2; omega⟩ := by ext; dsimp only; omega
            rw [heR'] at ihR
            have heP : (⟨v.1 - 1, by change v.1 - 1 < 3 * ctx.P - 2; omega⟩ : Fin ctx.E) = ⟨h - 2, by change h - 2 < 3 * ctx.P - 2; omega⟩ := Fin.ext hv1
            have heL : (⟨2 * v.1, by change 2 * v.1 < 3 * ctx.P - 2; omega⟩ : Fin ctx.E) = ⟨2 * h - 2, by change 2 * h - 2 < 3 * ctx.P - 2; omega⟩ := Fin.ext hvL
            have heR : (⟨2 * v.1 + 1, by change 2 * v.1 + 1 < 3 * ctx.P - 2; omega⟩ : Fin ctx.E) = ⟨2 * h - 1, by change 2 * h - 1 < 3 * ctx.P - 2; omega⟩ := Fin.ext hvR
            dsimp only at hspec_b
            rw [heP, heL, heR, hvH] at hspec_b
            dsimp only [buildAssign] at ihL ihR ⊢
            have hlt0 : h - 2 < 2 * ctx.P - 2 := by omega
            have hltL : 2 * h - 2 < 2 * ctx.P - 2 := by omega
            have hltR : 2 * h - 1 < 2 * ctx.P - 2 := by omega
            have hadd0 : h - 2 + 2 = h := by omega
            have haddL : 2 * h - 2 + 2 = 2 * h := by omega
            have haddR : 2 * h - 1 + 2 = 2 * h + 1 := by omega
            simp only [hlt0, hltL, hltR, dite_true, hadd0, haddL, haddR] at ihL ihR ⊢
            by_cases hslot : ctx.slotEdge b.1 < ctx.numEdges0
            · set e0 : Fin ctx.numEdges0 := ⟨ctx.slotEdge b.1, hslot⟩
              by_cases hint : ctx.isIntra e0 = false
              · set m := (ctx.maskIdx e0).1
                have hact : ctx.isActiveTreeSlot b.1 = true := by simp [isActiveTreeSlot, hslot, e0, hint]
                have hleaf : ctx.treeSlotLeaf b.1 = m := by simp [treeSlotLeaf, hslot, e0, m]
                have hch := inSubtree_children (K := ctx.K) (h := h) (m := m) (by omega) hh_ltP
                simp only [hact, hleaf, Bool.true_and, hslot, hint, dite_true, e0, m] at hspec_b ihL ihR ⊢
                by_cases hL : inSubtree ctx.K (2 * h) m = true
                · simp only [hL, ite_true, hch.1 hL, e0, m] at hspec_b ihL ⊢; rw [hspec_b.1, ihL]
                · by_cases hR : inSubtree ctx.K (2 * h + 1) m = true
                  · have hLf : inSubtree ctx.K (2 * h) m = false := Bool.eq_false_iff.mpr hL
                    simp only [hLf, hR, Bool.false_eq_true, ite_false, ite_true, hch.2.1 hR, e0, m] at hspec_b ihR ⊢
                    rw [hspec_b.1, ihR]
                  · have hLf : inSubtree ctx.K (2 * h) m = false := Bool.eq_false_iff.mpr hL
                    have hRf : inSubtree ctx.K (2 * h + 1) m = false := Bool.eq_false_iff.mpr hR
                    have hPf : inSubtree ctx.K h m = false :=
                      Bool.eq_false_iff.mpr fun hPt => (hch.2.2.2 hPt).elim hL hR
                    simp only [hLf, hRf, hPf, ite_false, Bool.false_eq_true, e0, m] at hspec_b ⊢; exact hspec_b.1
              · have hact : ctx.isActiveTreeSlot b.1 = false := by
                  simp [isActiveTreeSlot, hslot, e0, Bool.eq_true_of_not_eq_false hint]
                simp only [hact, Bool.false_and, Bool.false_eq_true, ite_false, hslot, hint,
                  dite_true, dite_false, e0] at hspec_b ⊢; exact hspec_b.1
            · have hact : ctx.isActiveTreeSlot b.1 = false := by simp [isActiveTreeSlot, hslot]
              simp only [hact, Bool.false_and, Bool.false_eq_true, ite_false, hslot, dite_false] at hspec_b ⊢
              exact hspec_b.1
          · rw [dif_neg hvI] at hspec
            have hv : v.1 < 2 * ctx.P - 1 := v.2
            have hspec_b := hspec.1 b
            have hv1 : v.1 - 1 = h - 2 := by simp [v]; omega
            have hvH : v.1 + 1 = h := by simp [v]; omega
            set m := h - ctx.P
            have hm_lt : m < ctx.P := by omega
            have hm_eq : v.1 + 1 - ctx.P = m := by omega
            have heP : (⟨v.1 - 1, by change v.1 - 1 < 3 * ctx.P - 2; omega⟩ : Fin ctx.E) =
                ⟨h - 2, by change h - 2 < 3 * ctx.P - 2; omega⟩ := Fin.ext hv1
            dsimp only at hspec_b; rw [heP] at hspec_b
            have hlt0 : h - 2 < 2 * ctx.P - 2 := by omega
            have hadd0 : h - 2 + 2 = h := by omega
            dsimp only [buildAssign]; simp only [hlt0, dite_true, hadd0]
            have hleaf_sub : ∀ m', inSubtree ctx.K h m' = decide (m' = m) := fun m' => by
              have hh_pm : h = 2 ^ ctx.K + m := by change h = ctx.P + m; omega
              rw [hh_pm]; exact inSubtree_leaf hm_lt
            by_cases hslot : ctx.slotEdge b.1 < ctx.numEdges0
            · set e0 : Fin ctx.numEdges0 := ⟨ctx.slotEdge b.1, hslot⟩
              by_cases hint : ctx.isIntra e0 = false
              · by_cases hmeq : (ctx.maskIdx e0).1 = m
                · have hcond : ∃ he : ctx.slotEdge b.1 < ctx.numEdges0,
                      ctx.isIntra ⟨ctx.slotEdge b.1, he⟩ = false ∧
                      (ctx.maskIdx ⟨ctx.slotEdge b.1, he⟩).1 = v.1 + 1 - ctx.P :=
                    ⟨hslot, hint, hmeq.trans hm_eq.symm⟩
                  rw [dif_pos hcond] at hspec_b
                  simp only [hslot, hint, dite_true, hleaf_sub, hmeq, decide_true, ite_true, extractInter, e0]
                  have hshift_eq : leafShift ctx.μ ⟨v.1 + 1 - ctx.P, by change v.1 + 1 - ctx.P < ctx.P; omega⟩ =
                      splitHi (s_exp := ctx.s_exp) (ctx.shift0 e0) := by
                    have hfin : (⟨v.1 + 1 - ctx.P, by change v.1 + 1 - ctx.P < ctx.P; omega⟩ : Fin ctx.P) = ctx.maskIdx e0 :=
                      Fin.ext (hm_eq.trans hmeq.symm)
                    rw [hfin]; exact ctx.leafShift_maskIdx e0 hint
                  by_cases hd : slotIsDst b.1 = true
                  · simp only [hd, ite_true] at hspec_b ⊢
                    rw [hspec_b]
                    have heqE : (⟨(2 * ctx.P - 2) + (v.1 + 1 - ctx.P), by change (2 * ctx.P - 2) + (v.1 + 1 - ctx.P) < 3 * ctx.P - 2; omega⟩ : Fin ctx.E) =
                        ⟨(2 * ctx.P - 2) + m, by change (2 * ctx.P - 2) + m < 3 * ctx.P - 2; omega⟩ := by
                      ext; dsimp only; omega
                    exact congrArg₂ (fun e' x' => assign e' x' _) heqE (congrArg (xorVec x_hi) hshift_eq)
                  · have hdf : slotIsDst b.1 = false := Bool.eq_false_iff.mpr hd
                    simp only [hdf, Bool.false_eq_true, ite_false] at hspec_b ⊢
                    rw [hspec_b]
                    have heqE : (⟨(2 * ctx.P - 2) + (v.1 + 1 - ctx.P), by change (2 * ctx.P - 2) + (v.1 + 1 - ctx.P) < 3 * ctx.P - 2; omega⟩ : Fin ctx.E) =
                        ⟨(2 * ctx.P - 2) + m, by change (2 * ctx.P - 2) + m < 3 * ctx.P - 2; omega⟩ := by
                      ext; dsimp only; omega
                    have heqB : (⟨e0.1 * ctx.S + ctx.slotRow b.1, ctx.edgeRow_lt_u e0 _ (ctx.slotRow_lt b.1)⟩ : Fin ctx.u) =
                        ⟨e0.1 * ctx.S + bitsToNat (natToBits ctx.s_exp (ctx.slotRow b.1)), ctx.edgeRow_lt_u e0 _ (bitsToNat_lt _)⟩ := by
                      ext; dsimp only; rw [bitsToNat_natToBits (ctx.slotRow_lt b.1)]
                    exact congrArg₂ (fun e' b' => assign e' x_hi b') heqE heqB
                · have hnotc : ¬ ∃ he : ctx.slotEdge b.1 < ctx.numEdges0,
                      ctx.isIntra ⟨ctx.slotEdge b.1, he⟩ = false ∧
                      (ctx.maskIdx ⟨ctx.slotEdge b.1, he⟩).1 = v.1 + 1 - ctx.P := by
                    rintro ⟨_, _, hm'⟩; exact hmeq (hm'.trans hm_eq)
                  rw [dif_neg hnotc] at hspec_b
                  simp only [hslot, hint, dite_true, hleaf_sub, hmeq, decide_false, ite_false,
                    Bool.false_eq_true, e0]; exact hspec_b
              · have hnotc : ¬ ∃ he : ctx.slotEdge b.1 < ctx.numEdges0,
                    ctx.isIntra ⟨ctx.slotEdge b.1, he⟩ = false ∧
                    (ctx.maskIdx ⟨ctx.slotEdge b.1, he⟩).1 = v.1 + 1 - ctx.P := by
                  rintro ⟨_, hi', _⟩; exact hint hi'
                rw [dif_neg hnotc] at hspec_b; simp only [hslot, hint, dite_true, dite_false, e0]; exact hspec_b
            · have hnotc : ¬ ∃ he : ctx.slotEdge b.1 < ctx.numEdges0,
                  ctx.isIntra ⟨ctx.slotEdge b.1, he⟩ = false ∧
                  (ctx.maskIdx ⟨ctx.slotEdge b.1, he⟩).1 = v.1 + 1 - ctx.P := by
                rintro ⟨hl', _, _⟩; exact hslot hl'
              rw [dif_neg hnotc] at hspec_b; simp only [hslot, dite_false]; exact hspec_b
      have he_fin : e = ⟨(e.1 + 2) - 2, by change (e.1 + 2) - 2 < 3 * ctx.P - 2; omega⟩ := by ext; simp
      rw [he_fin]; exact htree_eq (2 * ctx.P) (e.1 + 2) (by omega) (by omega) (by omega)
    · set m := e.1 - (2 * ctx.P - 2)
      have hm_lt : m < ctx.P := by have he2 : e.1 < 3 * ctx.P - 2 := e.2; omega
      set v : Fin ctx.H := ⟨ctx.P - 1 + m, by change ctx.P - 1 + m < 2 * ctx.P - 1; omega⟩
      have hv0 : v.1 ≠ 0 := by simp [v]; omega
      have hvI : ¬ (v.1 < ctx.P - 1) := by simp [v]
      have hspec := hall v hv0 x_hi
      unfold nonRootCond at hspec; rw [dif_neg hvI] at hspec
      have hm_eq : v.1 + 1 - ctx.P = m := by simp [v]; omega
      have he_eq : (⟨(2 * ctx.P - 2) + (v.1 + 1 - ctx.P), by
          have hv : v.1 < 2 * ctx.P - 1 := v.2; change (2 * ctx.P - 2) + (v.1 + 1 - ctx.P) < 3 * ctx.P - 2; omega⟩ : Fin ctx.E) = e := by
        ext; simp [hm_eq, m]; omega
      dsimp only [buildAssign]; simp only [he, dite_false]
      by_cases hloop : ctx.loopEdge b.1 < ctx.numEdges0
      · set e0 : Fin ctx.numEdges0 := ⟨ctx.loopEdge b.1, hloop⟩
        by_cases hint : ctx.isIntra e0 = false
        · by_cases hmeq : (ctx.maskIdx e0).1 = m
          · rw [dif_pos hloop, dif_pos hint, if_pos hmeq]
            dsimp only [extractInter]
            have h1 : e = ⟨(2 * ctx.P - 2) + (ctx.maskIdx ⟨ctx.loopEdge b.1, hloop⟩).1,
                by have := (ctx.maskIdx ⟨ctx.loopEdge b.1, hloop⟩).2; change (2 * ctx.P - 2) + _ < 3 * ctx.P - 2; omega⟩ := by
              ext; dsimp only; rw [hmeq]; omega
            have h2 : b = ⟨ctx.loopEdge b.1 * ctx.S + bitsToNat (natToBits ctx.s_exp (ctx.loopRow b.1)),
                ctx.edgeRow_lt_u ⟨ctx.loopEdge b.1, hloop⟩ _ (bitsToNat_lt _)⟩ := by
              ext; dsimp only; rw [bitsToNat_natToBits (ctx.loopRow_lt b.1)]
              unfold loopEdge loopRow; rw [mul_comm]; exact (Nat.div_add_mod b.1 ctx.S).symm
            exact congrArg₂ (fun e' b' => assign e' x_hi b') h1 h2
          · rw [dif_pos hloop, dif_pos hint, if_neg hmeq]
            have hact_f : ctx.isActiveLoopSlot m b.1 = false := by simp [isActiveLoopSlot, hloop, e0, hint, hmeq]
            have hzero := hspec.2 b (by simpa [hm_eq] using hact_f); rwa [he_eq] at hzero
        · rw [dif_pos hloop, dif_neg hint]
          have hact_f : ctx.isActiveLoopSlot m b.1 = false := by
            simp [isActiveLoopSlot, hloop, e0, Bool.eq_true_of_not_eq_false hint]
          have hzero := hspec.2 b (by simpa [hm_eq] using hact_f); rwa [he_eq] at hzero
      · rw [dif_neg hloop]
        have hact_f : ctx.isActiveLoopSlot m b.1 = false := by simp [isActiveLoopSlot, hloop]
        have hzero := hspec.2 b (by simpa [hm_eq] using hact_f); rwa [he_eq] at hzero
  · intro hEq
    set interA := ctx.extractInter assign
    rw [hEq]
    intro v hv0 x_hi
    unfold nonRootCond
    by_cases hvI : v.1 < ctx.P - 1
    · rw [dif_pos hvI]; dsimp only; intro b
      set h := v.1 + 1
      have hltP : h < ctx.P := by omega
      have hlt0 : v.1 - 1 < 2 * ctx.P - 2 := by omega
      have hltL : 2 * v.1 < 2 * ctx.P - 2 := by omega
      have hltR : 2 * v.1 + 1 < 2 * ctx.P - 2 := by omega
      have ha0 : v.1 - 1 + 2 = h := by omega
      have haL : 2 * v.1 + 2 = 2 * h := by omega
      have haR : 2 * v.1 + 1 + 2 = 2 * h + 1 := by omega
      dsimp only [buildAssign]
      simp only [hlt0, hltL, hltR, dite_true, ha0, haL, haR]
      by_cases hslot : ctx.slotEdge b.1 < ctx.numEdges0
      · set e0 : Fin ctx.numEdges0 := ⟨ctx.slotEdge b.1, hslot⟩
        by_cases hint : ctx.isIntra e0 = false
        · set m := (ctx.maskIdx e0).1
          have hact : ctx.isActiveTreeSlot b.1 = true := by simp [isActiveTreeSlot, hslot, e0, hint]
          have hleaf : ctx.treeSlotLeaf b.1 = m := by simp [treeSlotLeaf, hslot, e0, m]
          have hch := inSubtree_children (K := ctx.K) (h := h) (m := m) (by omega) hltP
          simp only [hact, hleaf, Bool.true_and, hslot, hint, dite_true, e0, m]
          by_cases hL : inSubtree ctx.K (2 * h) m = true
          · have hRf : inSubtree ctx.K (2 * h + 1) m = false :=
              Bool.eq_false_iff.mpr fun hR => hch.2.2.1 ⟨hL, hR⟩
            simp [hL, hch.1 hL, hRf, e0, m]
          · by_cases hR : inSubtree ctx.K (2 * h + 1) m = true
            · have hLf : inSubtree ctx.K (2 * h) m = false := Bool.eq_false_iff.mpr hL
              simp [hLf, hR, hch.2.1 hR, e0, m]
            · have hLf : inSubtree ctx.K (2 * h) m = false := Bool.eq_false_iff.mpr hL
              have hRf : inSubtree ctx.K (2 * h + 1) m = false := Bool.eq_false_iff.mpr hR
              have hPf : inSubtree ctx.K h m = false :=
                Bool.eq_false_iff.mpr fun hPt => (hch.2.2.2 hPt).elim hL hR
              simp [hLf, hRf, hPf, e0, m]
        · have hact : ctx.isActiveTreeSlot b.1 = false := by
            simp [isActiveTreeSlot, hslot, e0, Bool.eq_true_of_not_eq_false hint]
          simp [hact, hslot, hint, e0]
      · have hact : ctx.isActiveTreeSlot b.1 = false := by simp [isActiveTreeSlot, hslot]
        simp [hact, hslot]
    · rw [dif_neg hvI]; dsimp only
      have hv_lt : v.1 < 2 * ctx.P - 1 := v.2
      set h := v.1 + 1
      set m := h - ctx.P
      have hm_lt : m < ctx.P := by omega
      have hlt0 : v.1 - 1 < 2 * ctx.P - 2 := by omega
      have hnotL : ¬ ((2 * ctx.P - 2) + (v.1 + 1 - ctx.P) < 2 * ctx.P - 2) := by omega
      have hm_eq : v.1 + 1 - ctx.P = m := rfl
      have ha0 : v.1 - 1 + 2 = h := by omega
      have hleaf_sub : ∀ m', inSubtree ctx.K h m' = decide (m' = m) := fun m' => by
        have hh_pm : h = 2 ^ ctx.K + m := by change h = ctx.P + m; omega
        rw [hh_pm]; exact inSubtree_leaf hm_lt
      constructor
      · intro b
        dsimp only [buildAssign]
        simp only [hlt0, hnotL, dite_true, dite_false, ha0, Nat.add_sub_cancel_left]
        by_cases hcond : ∃ he : ctx.slotEdge b.1 < ctx.numEdges0,
            ctx.isIntra ⟨ctx.slotEdge b.1, he⟩ = false ∧
            (ctx.maskIdx ⟨ctx.slotEdge b.1, he⟩).1 = m
        · set e0 : Fin ctx.numEdges0 := ⟨ctx.slotEdge b.1, hcond.1⟩
          rw [dif_pos hcond]
          simp only [hcond.1, hcond.2.1, dite_true, hleaf_sub, hcond.2.2, decide_true, ite_true]
          have hshift_eq : leafShift ctx.μ ⟨m, hm_lt⟩ = splitHi (s_exp := ctx.s_exp) (ctx.shift0 e0) := by
            have hfin : (⟨m, hm_lt⟩ : Fin ctx.P) = ctx.maskIdx e0 := Fin.ext hcond.2.2.symm
            rw [hfin]; exact ctx.leafShift_maskIdx e0 hcond.2.1
          by_cases hd : slotIsDst b.1 = true
          · rw [if_pos hd, if_pos hd]
            have hle_eq : ctx.loopEdge (e0.1 * ctx.S + bitsToNat (xorVec (natToBits ctx.s_exp (ctx.slotRow b.1))
                (splitLo ctx.hs_le (ctx.shift0 e0)))) = e0.1 := by
              unfold loopEdge
              rw [mul_comm e0.1 ctx.S, Nat.mul_add_div ctx.hS_pos, Nat.div_eq_of_lt (bitsToNat_lt _), add_zero]
            have hlr_eq : ctx.loopRow (e0.1 * ctx.S + bitsToNat (xorVec (natToBits ctx.s_exp (ctx.slotRow b.1))
                (splitLo ctx.hs_le (ctx.shift0 e0)))) =
                bitsToNat (xorVec (natToBits ctx.s_exp (ctx.slotRow b.1)) (splitLo ctx.hs_le (ctx.shift0 e0))) := by
              unfold loopRow; rw [mul_comm e0.1 ctx.S, Nat.mul_add_mod, Nat.mod_eq_of_lt (bitsToNat_lt _)]
            dsimp only [e0] at hle_eq hlr_eq hshift_eq ⊢
            simp only [hle_eq, hcond.1, dite_true, hcond.2.1, hcond.2.2, hm_eq, ite_true, hlr_eq,
              natToBits_bitsToNat, hshift_eq]
          · rw [if_neg hd, if_neg hd]
            have hle_eq : ctx.loopEdge (e0.1 * ctx.S + ctx.slotRow b.1) = e0.1 := by
              unfold loopEdge
              rw [mul_comm e0.1 ctx.S, Nat.mul_add_div ctx.hS_pos,
                  Nat.div_eq_of_lt (ctx.slotRow_lt b.1), add_zero]
            have hlr_eq : ctx.loopRow (e0.1 * ctx.S + ctx.slotRow b.1) = ctx.slotRow b.1 := by
              unfold loopRow; rw [mul_comm e0.1 ctx.S, Nat.mul_add_mod, Nat.mod_eq_of_lt (ctx.slotRow_lt b.1)]
            dsimp only [e0] at hle_eq hlr_eq ⊢
            simp only [hle_eq, hcond.1, dite_true, hcond.2.1, hcond.2.2, hm_eq, ite_true, hlr_eq]
        · rw [dif_neg hcond]
          by_cases hslot : ctx.slotEdge b.1 < ctx.numEdges0
          · by_cases hint : ctx.isIntra ⟨ctx.slotEdge b.1, hslot⟩ = false
            · have hne : (ctx.maskIdx ⟨ctx.slotEdge b.1, hslot⟩).1 ≠ m := fun hm' => hcond ⟨hslot, hint, hm'⟩
              simp [hslot, hint, hleaf_sub, hne]
            · simp [hslot, hint]
          · simp [hslot]
      · intro b hact_f
        dsimp only [buildAssign]; simp only [hnotL, dite_false, Nat.add_sub_cancel_left]
        unfold isActiveLoopSlot at hact_f
        split_ifs at hact_f with hloop
        · simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not] at hact_f
          rcases hact_f with hi | hmne
          · simp [hloop, hi]
          · by_cases hint : ctx.isIntra ⟨ctx.loopEdge b.1, hloop⟩ = false
            · simp [hloop, hint, hmne]
            · simp [hloop, hint]
        · simp [hloop]

private lemma maskedNet_value_eq
    (tab0 : ∀ v : Fin ctx.numPos0, (Fin ctx.ν → Bool) → (Fin (ctx.localDeg0 v) → Bool) → ZMod p) :
    ({ mu := ctx.μ, numPos := ctx.H, numEdges := ctx.E, src := treeSrc ctx.μ, dst := treeDst ctx.μ,
       shift := treeShift ctx.μ, width := fun _ => ctx.u, localDeg := treeLocalDeg ctx.μ ctx.u,
       localPort := treeLocalPort ctx.μ ctx.u, localPort_valid := treeLocalPort_valid ctx.μ ctx.u,
       table := ctx.bktTable tab0 } : MaskedNet (ZMod p)).value =
    ({ mu := ctx.ν, numPos := ctx.numPos0, numEdges := ctx.numEdges0, src := ctx.src0, dst := ctx.dst0,
       shift := ctx.shift0, width := fun _ => 1, localDeg := ctx.localDeg0,
       localPort := ctx.localPort0, localPort_valid := ctx.localPort0_valid,
       table := tab0 } : MaskedNet (ZMod p)).value := by
  let nonRootProd (assign : ctx.FullAssign) : ZMod p :=
    ∏ v ∈ (Finset.univ : Finset (Fin ctx.H)).erase ctx.v0,
      ∏ x_hi : Fin ctx.μ → Bool,
        ctx.bktTable tab0 v x_hi fun p' =>
          let info := treeLocalPort ctx.μ ctx.u v p'
          let bx := if info.2.2 then xorVec x_hi (treeShift ctx.μ info.1) else x_hi
          assign info.1 bx info.2.1
  have hnr : ∀ assign, nonRootProd assign = if assign = ctx.buildAssign (ctx.extractInter assign) then 1 else 0 := by
    intro assign
    rw [if_congr (ctx.allValid_iff_buildAssign assign).symm rfl rfl]
    by_cases hall : ∀ (v : Fin ctx.H) (hv0 : v.1 ≠ 0) (x_hi : Fin ctx.μ → Bool), ctx.nonRootCond assign v hv0 x_hi
    · rw [if_pos hall]
      refine Finset.prod_eq_one fun v hv => Finset.prod_eq_one fun x_hi _ => ?_
      have hv0 : v.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hv).1 (Fin.ext h0)
      simp only [bktTable, hv0, dite_false]
      rw [ctx.nonRootNet_eval_at assign v hv0 x_hi, if_pos (hall v hv0 x_hi)]
    · rw [if_neg hall]; push Not at hall
      rcases hall with ⟨v, hv0, x_hi, hbad⟩
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun heq => hv0 (congrArg Fin.val heq), Finset.mem_univ v⟩) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ x_hi) ?_
      simp only [bktTable, hv0, dite_false]
      rw [ctx.nonRootNet_eval_at assign v hv0 x_hi, if_neg hbad]
  have hMbkt_eq :
      ({ mu := ctx.μ, numPos := ctx.H, numEdges := ctx.E, src := treeSrc ctx.μ, dst := treeDst ctx.μ,
         shift := treeShift ctx.μ, width := fun _ => ctx.u, localDeg := treeLocalDeg ctx.μ ctx.u,
         localPort := treeLocalPort ctx.μ ctx.u, localPort_valid := treeLocalPort_valid ctx.μ ctx.u,
         table := ctx.bktTable tab0 } : MaskedNet (ZMod p)).value =
      ∑ interA : ctx.InterAssign,
        ∏ x_hi : Fin ctx.μ → Bool,
          (ctx.rootNet tab0 x_hi).eval (fun p' =>
            let info := treeLocalPort ctx.μ ctx.u ctx.v0 p'
            let bx := if info.2.2 then xorVec x_hi (treeShift ctx.μ info.1) else x_hi
            ctx.buildAssign interA info.1 bx info.2.1) := by
    unfold MaskedNet.value
    have hfactor : ∀ assign : ctx.FullAssign,
        (∏ v : Fin ctx.H, ∏ x_hi : Fin ctx.μ → Bool,
          ctx.bktTable tab0 v x_hi fun p' =>
            let info := treeLocalPort ctx.μ ctx.u v p'
            let bx := if info.2.2 then xorVec x_hi (treeShift ctx.μ info.1) else x_hi
            assign info.1 bx info.2.1) =
        (∏ x_hi : Fin ctx.μ → Bool,
          (ctx.rootNet tab0 x_hi).eval fun p' =>
            let info := treeLocalPort ctx.μ ctx.u ctx.v0 p'
            let bx := if info.2.2 then xorVec x_hi (treeShift ctx.μ info.1) else x_hi
            assign info.1 bx info.2.1) * nonRootProd assign := by
      intro assign
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ctx.v0)]
      rfl
    simp_rw [show ∀ assign : ctx.FullAssign,
        (∏ v : Fin ctx.H, ∏ x_hi : Fin ctx.μ → Bool,
          ctx.bktTable tab0 v x_hi fun p' =>
            let info := treeLocalPort ctx.μ ctx.u v p'
            let bx := if info.2.2 then fun k => xor (x_hi k) (treeShift ctx.μ info.1 k) else x_hi
            assign info.1 bx info.2.1) =
        (∏ x_hi : Fin ctx.μ → Bool,
          (ctx.rootNet tab0 x_hi).eval fun p' =>
            let info := treeLocalPort ctx.μ ctx.u ctx.v0 p'
            let bx := if info.2.2 then xorVec x_hi (treeShift ctx.μ info.1) else x_hi
            assign info.1 bx info.2.1) * nonRootProd assign from hfactor]
    simp_rw [hnr, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun a _ => ctx.extractInter a) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ h₁ a₂ h₂ heq
      rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2, heq]
    · intro interA _
      refine ⟨ctx.buildAssign interA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ctx.extractInter_buildAssign interA⟩
      rw [ctx.extractInter_buildAssign]
    · intro a ha; conv_lhs => rw [(Finset.mem_filter.mp ha).2]
  rw [hMbkt_eq]
  dsimp only [rootNet]
  simp_rw [TensorNet.eval, Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  let IntAssign := (Fin ctx.μ → Bool) → Fin ctx.nE_r → Bool
  let assignEquiv : ctx.InterAssign × IntAssign ≃ (Fin ctx.numEdges0 → (Fin ctx.ν → Bool) → Fin 1 → Bool) :=
    { toFun := fun ⟨interA, intA⟩ e0 x _ =>
        if hi : ctx.isIntra e0 = true then
          intA (splitHi x) (finProdFinEquiv (⟨bitsToNat (splitLo ctx.hs_le x), bitsToNat_lt _⟩, ctx.intraEquiv ⟨e0, hi⟩))
        else
          interA ⟨e0, Bool.eq_false_iff.mpr hi⟩ (splitHi x) (splitLo ctx.hs_le x)
      invFun := fun a0 =>
        (fun e x_hi y => a0 e.1 (mergeBits ctx.hs_le y x_hi) ⟨0, by omega⟩,
         fun x_hi e_r =>
           let pr := finProdFinEquiv.symm e_r
           a0 (ctx.intraEquiv.symm pr.2).1 (mergeBits ctx.hs_le (natToBits ctx.s_exp pr.1.1) x_hi) ⟨0, by omega⟩)
      left_inv := fun ⟨interA, intA⟩ => by
        apply Prod.ext
        · funext e x_hi y
          simp only [e.2, Bool.false_eq_true, dite_false, splitHi_mergeBits, splitLo_mergeBits]
        · funext x_hi e_r
          dsimp only
          have hi : ctx.isIntra (ctx.intraEquiv.symm (finProdFinEquiv.symm e_r).2).1 = true :=
            (ctx.intraEquiv.symm (finProdFinEquiv.symm e_r).2).2
          rw [dif_pos hi]
          simp only [splitHi_mergeBits, splitLo_mergeBits]
          congr 1
          have h1 : (⟨bitsToNat (natToBits ctx.s_exp (finProdFinEquiv.symm e_r).1.1), bitsToNat_lt _⟩ : Fin ctx.S) =
              (finProdFinEquiv.symm e_r).1 := by
            ext; exact bitsToNat_natToBits (finProdFinEquiv.symm e_r).1.2
          have h2 : ctx.intraEquiv ⟨(ctx.intraEquiv.symm (finProdFinEquiv.symm e_r).2).1, hi⟩ =
              (finProdFinEquiv.symm e_r).2 := by simp
          rw [h1, h2]; exact finProdFinEquiv.apply_symm_apply e_r
      right_inv := fun a0 => by
        funext e0 x b
        have hb : b = ⟨0, by omega⟩ := Subsingleton.elim b _
        subst hb; dsimp only
        split_ifs with hi
        · simp only [Equiv.symm_apply_apply, natToBits_bitsToNat, mergeBits_split]
        · simp only [mergeBits_split] }
  unfold MaskedNet.value
  rw [← Equiv.sum_comp assignEquiv]
  refine Finset.sum_congr rfl fun ⟨interA, intA⟩ _ => ?_
  let idxEquiv : (Fin ctx.μ → Bool) × Fin ctx.nV_r ≃ Fin ctx.numPos0 × (Fin ctx.ν → Bool) :=
    { toFun := fun ⟨x_hi, i⟩ =>
        (ctx.rootVertPos i, mergeBits ctx.hs_le (natToBits ctx.s_exp (ctx.rootVertRow i).1) x_hi)
      invFun := fun ⟨v_tr, x⟩ =>
        (splitHi x, ctx.rootVertMk ⟨bitsToNat (splitLo ctx.hs_le x), bitsToNat_lt _⟩ v_tr)
      left_inv := fun ⟨x_hi, i⟩ => by
        apply Prod.ext
        · exact splitHi_mergeBits ctx.hs_le _ _
        · ext
          simp only [splitLo_mergeBits, rootVertMk]
          rw [bitsToNat_natToBits (ctx.rootVertRow i).2]
          simp only [rootVertRow, rootVertPos]
          rw [mul_comm]; exact Nat.div_add_mod i.1 ctx.numPos0
      right_inv := fun ⟨v_tr, x⟩ => by
        apply Prod.ext
        · exact ctx.rootVertPos_mk _ _
        · dsimp only; rw [ctx.rootVertRow_mk]; simp only [natToBits_bitsToNat, mergeBits_split] }
  have hL : (∏ i : Fin ctx.μ → Bool, ∏ x : Fin ctx.nV_r,
      tab0 (ctx.rootVertPos x) (mergeBits ctx.hs_le (natToBits ctx.s_exp (ctx.rootVertRow x).1) i)
        fun p_1 => Sum.elim ((interA, intA).2 i)
          (fun p' =>
            ctx.buildAssign (interA, intA).1 (treeLocalPort ctx.μ ctx.u ctx.v0 p').1
              (if (treeLocalPort ctx.μ ctx.u ctx.v0 p').2.2 = true then
                xorVec i (treeShift ctx.μ (treeLocalPort ctx.μ ctx.u ctx.v0 p').1)
              else i)
              (treeLocalPort ctx.μ ctx.u ctx.v0 p').2.1)
          (ctx.wire_r x p_1)) =
      ∏ p : (Fin ctx.μ → Bool) × Fin ctx.nV_r,
        tab0 (ctx.rootVertPos p.2) (mergeBits ctx.hs_le (natToBits ctx.s_exp (ctx.rootVertRow p.2).1) p.1)
          fun p_1 => Sum.elim ((interA, intA).2 p.1)
            (fun p' =>
              ctx.buildAssign (interA, intA).1 (treeLocalPort ctx.μ ctx.u ctx.v0 p').1
                (if (treeLocalPort ctx.μ ctx.u ctx.v0 p').2.2 = true then
                  xorVec p.1 (treeShift ctx.μ (treeLocalPort ctx.μ ctx.u ctx.v0 p').1)
                else p.1)
                (treeLocalPort ctx.μ ctx.u ctx.v0 p').2.1)
            (ctx.wire_r p.2 p_1) :=
    (Fintype.prod_prod_type (fun p : (Fin ctx.μ → Bool) × Fin ctx.nV_r =>
      tab0 (ctx.rootVertPos p.2) (mergeBits ctx.hs_le (natToBits ctx.s_exp (ctx.rootVertRow p.2).1) p.1)
        fun p_1 => Sum.elim ((interA, intA).2 p.1)
          (fun p' =>
            ctx.buildAssign (interA, intA).1 (treeLocalPort ctx.μ ctx.u ctx.v0 p').1
              (if (treeLocalPort ctx.μ ctx.u ctx.v0 p').2.2 = true then
                xorVec p.1 (treeShift ctx.μ (treeLocalPort ctx.μ ctx.u ctx.v0 p').1)
              else p.1)
              (treeLocalPort ctx.μ ctx.u ctx.v0 p').2.1)
          (ctx.wire_r p.2 p_1))).symm
  have hR : (∏ v : Fin ctx.numPos0, ∏ x : Fin ctx.ν → Bool,
      tab0 v x fun p_1 =>
        let info := ctx.localPort0 v p_1
        let bx := if info.2.2 then fun k => xor (x k) (ctx.shift0 info.1 k) else x
        assignEquiv (interA, intA) info.1 bx info.2.1) =
      ∏ p : Fin ctx.numPos0 × (Fin ctx.ν → Bool),
        tab0 p.1 p.2 fun p_1 =>
          let info := ctx.localPort0 p.1 p_1
          let bx := if info.2.2 then fun k => xor (p.2 k) (ctx.shift0 info.1 k) else p.2
          assignEquiv (interA, intA) info.1 bx info.2.1 :=
    (Fintype.prod_prod_type (fun p : Fin ctx.numPos0 × (Fin ctx.ν → Bool) =>
      tab0 p.1 p.2 fun p_1 =>
        let info := ctx.localPort0 p.1 p_1
        let bx := if info.2.2 then fun k => xor (p.2 k) (ctx.shift0 info.1 k) else p.2
        assignEquiv (interA, intA) info.1 bx info.2.1)).symm
  dsimp only
  rw [hL, hR]
  rw [← Equiv.prod_comp idxEquiv]
  refine Finset.prod_congr rfl fun ⟨x_hi, i⟩ _ => ?_
  dsimp only [rootNet, idxEquiv, Equiv.coe_fn_mk]
  apply congrArg (tab0 _ _)
  funext q
  dsimp only [wire_r, assignEquiv, Equiv.coe_fn_mk]
  let v_tr := ctx.rootVertPos i
  let y_idx := ctx.rootVertRow i
  let info := ctx.localPort0 v_tr q
  let e0 := info.1
  let side := info.2.2
  let y_bits := natToBits ctx.s_exp y_idx.1
  by_cases hi : ctx.isIntra e0 = true
  · rw [dif_pos hi, dif_pos hi]
    simp only [Sum.elim_inl]
    have hsh_hi : splitHi (s_exp := ctx.s_exp) (ctx.shift0 e0) = fun _ => false := (ctx.isIntra_iff e0).mp hi
    cases hs : (ctx.localPort0 (ctx.rootVertPos i) q).2.2
    · simp only [Bool.false_eq_true, ite_false, splitHi_mergeBits, splitLo_mergeBits]
      refine congrArg (intA x_hi) (congrArg finProdFinEquiv (Prod.ext ?_ rfl))
      ext; exact (bitsToNat_natToBits (ctx.rootVertRow i).2).symm
    · simp only [ite_true]
      have hbx : (fun k => xor (mergeBits ctx.hs_le y_bits x_hi k) (ctx.shift0 e0 k)) =
          mergeBits ctx.hs_le (xorVec y_bits (splitLo ctx.hs_le (ctx.shift0 e0))) x_hi := by
        have h1 : ctx.shift0 e0 = mergeBits ctx.hs_le (splitLo ctx.hs_le (ctx.shift0 e0)) (splitHi (ctx.shift0 e0)) :=
          (mergeBits_split ctx.hs_le _).symm
        conv_lhs => rw [h1, hsh_hi]
        change xorVec (mergeBits ctx.hs_le y_bits x_hi) (mergeBits ctx.hs_le (splitLo ctx.hs_le (ctx.shift0 e0)) (fun _ => false)) = _
        rw [mergeBits_xorVec]
        exact congrArg (mergeBits ctx.hs_le _) (funext fun j => by simp [xorVec])
      have hhi : splitHi (fun k => xor (mergeBits ctx.hs_le y_bits x_hi k) (ctx.shift0 e0 k)) = x_hi := by
        rw [hbx, splitHi_mergeBits]
      have hlo : splitLo ctx.hs_le (fun k => xor (mergeBits ctx.hs_le y_bits x_hi k) (ctx.shift0 e0 k)) =
          xorVec y_bits (splitLo ctx.hs_le (ctx.shift0 e0)) := by
        rw [hbx, splitLo_mergeBits]
      dsimp only [e0, v_tr, y_idx, info, y_bits] at hhi hlo
      rw [hhi]
      refine congrArg (intA x_hi) (congrArg finProdFinEquiv (Prod.ext ?_ rfl))
      ext; dsimp only; rw [hlo]
  · have hf : ctx.isIntra e0 = false := Bool.eq_false_iff.mpr hi
    let m := (ctx.maskIdx e0).1
    let baseSlot : ℕ := 2 * (e0.1 * ctx.S + y_idx.1) + (if side then 1 else 0)
    have hbase_lt : baseSlot < ctx.u := ctx.baseSlot_lt_u e0 y_idx.1 y_idx.2 side
    have hd2 : baseSlot / 2 = e0.1 * ctx.S + y_idx.1 := by
      dsimp only [baseSlot]
      by_cases hs : side = true <;> simp [hs] <;> omega
    have hse_eq : ctx.slotEdge baseSlot = e0.1 := by
      unfold slotEdge; rw [hd2, mul_comm e0.1 ctx.S, Nat.mul_add_div ctx.hS_pos, Nat.div_eq_of_lt y_idx.2, add_zero]
    have hsr_eq : ctx.slotRow baseSlot = y_idx.1 := by
      unfold slotRow; rw [hd2, mul_comm e0.1 ctx.S, Nat.mul_add_mod, Nat.mod_eq_of_lt y_idx.2]
    have hsd_eq : slotIsDst baseSlot = side := by
      unfold slotIsDst; dsimp only [baseSlot]
      by_cases hs : side = true
      · simp [hs]
      · have hsf : side = false := Bool.eq_false_iff.mpr hs
        simp [hsf]
    have hP := ctx.hP_ge2
    have h1lt : 1 < 2 ^ ctx.K := by change 1 < ctx.P; omega
    have hroot_sub := inSubtree_children (K := ctx.K) (h := 1) (m := m) (by omega) h1lt
    have hsub1 : inSubtree ctx.K 1 m = true := inSubtree_root ctx.K m (ctx.maskIdx e0).2
    have h2or3 : inSubtree ctx.K 2 m = true ∨ inSubtree ctx.K 3 m = true := hroot_sub.2.2.2 hsub1
    have h2lt : (0 : ℕ) < 2 * ctx.P - 2 := by omega
    have h3lt : (1 : ℕ) < 2 * ctx.P - 2 := by omega
    rw [dif_neg hi, dif_neg hi]
    have hstep : Sum.elim (intA x_hi)
        (fun p' =>
          let infoT := treeLocalPort ctx.μ ctx.u ctx.v0 p'
          let bx := if infoT.2.2 then xorVec x_hi (treeShift ctx.μ infoT.1) else x_hi
          ctx.buildAssign interA infoT.1 bx infoT.2.1)
        (if inSubtree ctx.K 2 m = true then
          Sum.inr ⟨baseSlot, by simp [treeLocalDeg]; omega⟩
        else
          Sum.inr ⟨ctx.u + baseSlot, by simp [treeLocalDeg]; omega⟩) =
        if side then
          interA ⟨e0, hf⟩ (xorVec x_hi (splitHi (s_exp := ctx.s_exp) (ctx.shift0 e0)))
            (xorVec y_bits (splitLo ctx.hs_le (ctx.shift0 e0)))
        else
          interA ⟨e0, hf⟩ x_hi y_bits := by
      have hv0_eq : ctx.v0.1 = 0 := rfl
      by_cases hL : inSubtree ctx.K 2 m = true
      · simp only [hL, ite_true, Sum.elim_inr, treeLocalPort, hv0_eq, hbase_lt, dite_true,
          Bool.false_eq_true, ite_false, buildAssign, h2lt, Nat.zero_add, hse_eq, e0.2, hf, hsr_eq, hsd_eq, m]
        rfl
      · have hR : inSubtree ctx.K 3 m = true := h2or3.resolve_left hL
        have hnot : ¬ (ctx.u + baseSlot < ctx.u) := by omega
        simp only [hL, ite_false, Sum.elim_inr, treeLocalPort, hnot, dite_true, dite_false,
          Bool.false_eq_true, Nat.add_sub_cancel_left, buildAssign, h3lt,
          hse_eq, e0.2, hf, hsr_eq, hsd_eq, hR, ite_true, m]
        rfl
    rw [hstep]
    cases hs : (ctx.localPort0 (ctx.rootVertPos i) q).2.2
    · simp only [Bool.false_eq_true, ite_false, splitHi_mergeBits, splitLo_mergeBits, side, info, v_tr, hs]
      rfl
    · simp only [ite_true, side, info, v_tr, hs]
      have hbx : (fun k => xor (mergeBits ctx.hs_le y_bits x_hi k) (ctx.shift0 e0 k)) =
          mergeBits ctx.hs_le (xorVec y_bits (splitLo ctx.hs_le (ctx.shift0 e0)))
            (xorVec x_hi (splitHi (s_exp := ctx.s_exp) (ctx.shift0 e0))) := by
        conv_lhs => rw [← mergeBits_split ctx.hs_le (ctx.shift0 e0)]
        exact mergeBits_xorVec ctx.hs_le _ _ _ _
      dsimp only [e0, v_tr, y_idx, info, y_bits] at hbx
      rw [hbx, splitHi_mergeBits, splitLo_mergeBits]

end BktCtx

/-! ## Section 7: Top-level proof of `speedup_bucketing` -/

theorem speedup_bucketing_proof :
    ∃ C_bkt : ℕ, 1 ≤ C_bkt ∧
      ∀ (p : ℕ) [Fact (Nat.Prime p)] (w : ℕ) (prog : RAMProgram)
        (T R s_exp u_unit : ℕ),
        1 ≤ w → 1 ≤ T → 1 ≤ R → R ≤ 2 ^ w →
        let ν : ℕ := Nat.clog 2 (R + 2 * T + 1)
        s_exp < ν → 1 ≤ u_unit →
        let S : ℕ := 2 ^ s_exp
        let μ : ℕ := ν - s_exp
        ∃ (H numEdges u : ℕ)
          (hH_pos : 1 ≤ H)
          (src dst : Fin numEdges → Fin H)
          (shift : Fin numEdges → (Fin μ → Bool))
          (localDeg : Fin H → ℕ)
          (localPort : ∀ v : Fin H, Fin (localDeg v) → Σ _e : Fin numEdges, Fin u × Bool)
          (localPort_valid : ∀ v p',
            let info := localPort v p'
            (info.2.2 = false → src info.1 = v) ∧ (info.2.2 = true → dst info.1 = v))
          (tableOf : (ℕ → BitVec w) → ∀ v : Fin H,
            (Fin μ → Bool) → (Fin (localDeg v) → Bool) → ZMod p),
          H ≤ C_bkt * (μ + 1) ∧
          H ≤ numEdges ∧
          numEdges ≤ C_bkt * (μ + 1) ∧
          1 ≤ u ∧
          u_unit ∣ u ∧
          u ≤ C_bkt * (prog.length + 1) * S * (w + ν + 1) ^ 4 + 2 * u_unit ∧
          (∀ v : Fin H,
            (Finset.univ.filter (fun e => src e = v)).card +
            (Finset.univ.filter (fun e => dst e = v)).card ≤ 3) ∧
          (∀ v : Fin H, localDeg v ≤ 3 * u) ∧
          (∀ v : Fin H, Function.Injective (localPort v)) ∧
          (∀ (D : ℕ → BitVec w), (∀ a, R ≤ a → D a = 0) →
            ({ mu := μ
               numPos := H
               numEdges := numEdges
               src := src
               dst := dst
               shift := shift
               width := fun _ => u
               localDeg := localDeg
               localPort := localPort
               localPort_valid := localPort_valid
               table := tableOf D } : MaskedNet (ZMod p)).value =
              ramAcceptCount p prog T D) ∧
          (let v0 : Fin H := ⟨0, hH_pos⟩
           ∃ (numPos0 nV_r nE_r : ℕ)
             (deg_r : Fin nV_r → ℕ)
             (wire_r : ∀ i : Fin nV_r, Fin (deg_r i) → Fin nE_r ⊕ Fin (localDeg v0))
             (hdeg_r : ∀ i : Fin nV_r, deg_r i ≤ 3)
             (hint_r : ∀ e : Fin nE_r,
               (Finset.univ.filter fun vp : Σ i : Fin nV_r, Fin (deg_r i) =>
                 wire_r vp.1 vp.2 = Sum.inl e).card ≤ 2)
             (hext_r : ∀ b : Fin (localDeg v0),
               (Finset.univ.filter fun vp : Σ i : Fin nV_r, Fin (deg_r i) =>
                 wire_r vp.1 vp.2 = Sum.inr b).card ≤ 1)
             (posOf : Fin nV_r → Fin numPos0)
             (rowOf : Fin nV_r → Fin S)
             (g_tab : ℕ)
             (in1 in2 : Fin g_tab → ℕ)
             (hin1 : ∀ i : Fin g_tab, in1 i < (Nat.clog 2 (numPos0 + 1) + ν + w + 3) + 1 + i.1)
             (hin2 : ∀ i : Fin g_tab, in2 i < (Nat.clog 2 (numPos0 + 1) + ν + w + 3) + 1 + i.1)
             (gateFn : Fin g_tab → Bool → Bool → Bool)
             (tabOut : Fin ((Nat.clog 2 (numPos0 + 1) + ν + w + 3) + 1 + g_tab)),
             numPos0 ≤ C_bkt * (prog.length + 1) * (w + ν + 1) ^ 4 ∧
             nV_r ≤ C_bkt * (prog.length + 1) * S * (w + ν + 1) ^ 4 ∧
             nE_r ≤ C_bkt * (prog.length + 1) * S * (w + ν + 1) ^ 4 ∧
             g_tab ≤ C_bkt * (prog.length + 1) ^ 2 * (w + ν + 1) ^ 8 ∧
             let nP := Nat.clog 2 (numPos0 + 1)
             let ℓ_tab := nP + ν + w + 3
             let circEval : (Fin ℓ_tab → Bool) → Fin (ℓ_tab + 1 + g_tab) → Bool := fun inp =>
               Fin.foldl g_tab
                 (fun wv i =>
                   Function.update wv ⟨ℓ_tab + 1 + i.1, by omega⟩
                     (gateFn i (wv ⟨in1 i, by have := hin1 i; omega⟩)
                               (wv ⟨in2 i, by have := hin2 i; omega⟩)))
                 (fun j => if h : j.1 < ℓ_tab then inp ⟨j.1, h⟩ else false)
             ∀ (D : ℕ → BitVec w) (x_hi : Fin μ → Bool),
               let D_bkt : Fin S → BitVec w := fun r =>
                 if bitsToNat x_hi * S + r.1 < R then D (bitsToNat x_hi * S + r.1) else 0
               let rootTab : ∀ i : Fin nV_r, (Fin (deg_r i) → Bool) → ZMod p := fun i a =>
                 let inp : Fin ℓ_tab → Bool := fun j =>
                   if h1 : j.1 < nP then Nat.testBit (posOf i).1 j.1
                   else if h2 : j.1 < nP + s_exp then Nat.testBit (rowOf i).1 (j.1 - nP)
                   else if h3 : j.1 < nP + ν then x_hi ⟨j.1 - (nP + s_exp), by omega⟩
                   else if h4 : j.1 < nP + ν + w then (D_bkt (rowOf i)).getLsbD (j.1 - (nP + ν))
                   else
                     let q := j.1 - (nP + ν + w)
                     if hq : q < deg_r i then a ⟨q, hq⟩ else false
                 if circEval inp tabOut then (1 : ZMod p) else 0
               ({ numVerts := nV_r
                  numIntEdges := nE_r
                  deg := deg_r
                  wire := wire_r
                  int_deg_le_two := hint_r
                  ext_deg_le_one := hext_r
                  table := rootTab } : TensorNet (ZMod p) (localDeg v0)).eval =
                 tableOf D v0 x_hi) ∧
          (∀ (v : Fin H) (_hv : v.1 ≠ 0),
            ∃ Nv : TensorNet (ZMod p) (localDeg v),
              Nv.isTrivalent ∧
              Nv.numVerts ≤ 2 * u ∧
              Nv.numIntEdges = 0 ∧
              (∀ i a, Nv.table i a = 0 ∨ Nv.table i a = 1) ∧
              ∀ (D : ℕ → BitVec w) (x_hi : Fin μ → Bool),
                Nv.eval = tableOf D v x_hi) := by
  obtain ⟨C₃, hC₃⟩ := SimpleOmega94.trace_network_circuit
  refine ⟨max 12 (2 * C₃ + 1), by omega, ?_⟩
  intro p _ w prog T R s_exp u_unit hw hT hR hRw ν hs_lt hu_unit S μ
  obtain ⟨_, _, numPos0, numEdges0, src0, dst0, shift0, localDeg0, localPort0,
          localPort0_valid, tableOf0, hnumPos0, hnumEdges0, hlocalDeg0, hlocalPort0_inj,
          hshift0, _, _, _, hcirc, hval0⟩ :=
    hC₃ p w prog T R hw hT hR hRw
  obtain ⟨g_tab, in1, in2, hin1, hin2, gateFn, tabOut, hg_tab, hcirc_spec⟩ := hcirc
  let ctx : BktCtx p :=
    { ν := ν, s_exp := s_exp, hs_lt := hs_lt, u_unit := u_unit, hu_unit := hu_unit,
      numPos0 := numPos0, numEdges0 := numEdges0, src0 := src0, dst0 := dst0,
      shift0 := shift0, localDeg0 := localDeg0, localPort0 := localPort0,
      localPort0_valid := localPort0_valid, hlocalDeg0 := hlocalDeg0,
      hlocalPort0_inj := hlocalPort0_inj, hshift0 := hshift0 }
  refine ⟨ctx.H, ctx.E, ctx.u, ctx.hH_pos, treeSrc μ, treeDst μ, treeShift μ,
    treeLocalDeg μ ctx.u, treeLocalPort μ ctx.u, treeLocalPort_valid μ ctx.u,
    fun D => ctx.bktTable (tableOf0 D), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ctx.H ≤ 8 * (μ + 1) := HTree_le μ
    have h2 : 8 ≤ max 12 (2 * C₃ + 1) := by omega
    nlinarith
  · exact HTree_le_ETree μ
  · have h1 : ctx.E ≤ 12 * (μ + 1) := ETree_le μ
    have h2 : 12 ≤ max 12 (2 * C₃ + 1) := by omega
    nlinarith
  · exact ctx.hu_pos
  · exact ctx.hu_dvd
  · have h1 := ctx.hu_le
    have h2 : 2 * C₃ ≤ max 12 (2 * C₃ + 1) := by omega
    calc ctx.u ≤ 2 * S * numEdges0 + 2 * u_unit := h1
      _ ≤ 2 * S * (C₃ * (prog.length + 1) * (w + ν + 1) ^ 4) + 2 * u_unit := by gcongr
      _ = (2 * C₃) * (prog.length + 1) * S * (w + ν + 1) ^ 4 + 2 * u_unit := by ring
      _ ≤ max 12 (2 * C₃ + 1) * (prog.length + 1) * S * (w + ν + 1) ^ 4 + 2 * u_unit := by gcongr
  · exact tree_deg_le_three μ
  · intro v; unfold treeLocalDeg; split_ifs <;> omega
  · exact treeLocalPort_inj μ ctx.u
  · intro D hD
    rw [ctx.maskedNet_value_eq (tableOf0 D), hval0 D hD]
  · refine ⟨numPos0, ctx.nV_r, ctx.nE_r, ctx.deg_r, ctx.wire_r,
      fun i => hlocalDeg0 _, ctx.wire_r_int_deg, ctx.wire_r_ext_deg,
      ctx.rootVertPos, ctx.rootVertRow,
      g_tab, in1, in2, hin1, hin2, gateFn, tabOut, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : C₃ ≤ max 12 (2 * C₃ + 1) := by omega
      calc numPos0 ≤ C₃ * (prog.length + 1) * (w + ν + 1) ^ 4 := hnumPos0
        _ ≤ max 12 (2 * C₃ + 1) * (prog.length + 1) * (w + ν + 1) ^ 4 := by gcongr
    · have h1 : C₃ ≤ max 12 (2 * C₃ + 1) := by omega
      calc ctx.nV_r = S * numPos0 := rfl
        _ ≤ S * (C₃ * (prog.length + 1) * (w + ν + 1) ^ 4) := by gcongr
        _ = C₃ * (prog.length + 1) * S * (w + ν + 1) ^ 4 := by ring
        _ ≤ max 12 (2 * C₃ + 1) * (prog.length + 1) * S * (w + ν + 1) ^ 4 := by gcongr
    · have h1 : C₃ ≤ max 12 (2 * C₃ + 1) := by omega
      calc ctx.nE_r = S * ctx.numIntra := rfl
        _ ≤ S * numEdges0 := Nat.mul_le_mul_left S ctx.numIntra_le
        _ ≤ S * (C₃ * (prog.length + 1) * (w + ν + 1) ^ 4) := by gcongr
        _ = C₃ * (prog.length + 1) * S * (w + ν + 1) ^ 4 := by ring
        _ ≤ max 12 (2 * C₃ + 1) * (prog.length + 1) * S * (w + ν + 1) ^ 4 := by gcongr
    · have h1 : C₃ ≤ max 12 (2 * C₃ + 1) := by omega
      calc g_tab ≤ C₃ * (prog.length + 1) ^ 2 * (w + ν + 1) ^ 8 := hg_tab
        _ ≤ max 12 (2 * C₃ + 1) * (prog.length + 1) ^ 2 * (w + ν + 1) ^ 8 := by gcongr
    · intro nP ℓ_tab circEval D x_hi
      change ({ numVerts := ctx.nV_r, numIntEdges := ctx.nE_r, deg := ctx.deg_r,
                wire := ctx.wire_r, int_deg_le_two := ctx.wire_r_int_deg,
                ext_deg_le_one := ctx.wire_r_ext_deg, table := _ } :
                TensorNet (ZMod p) (treeLocalDeg ctx.μ ctx.u ctx.v0)).eval =
             ctx.bktTable (tableOf0 D) ctx.v0 x_hi
      have htab_eq : ctx.bktTable (tableOf0 D) ctx.v0 x_hi = (ctx.rootNet (tableOf0 D) x_hi).eval := by
        simp [BktCtx.bktTable]
      rw [htab_eq]
      funext ext
      unfold TensorNet.eval
      refine Finset.sum_congr rfl fun assign _ => Finset.prod_congr rfl fun i _ => ?_
      dsimp only [BktCtx.rootNet]
      let a := fun q : Fin (ctx.deg_r i) => Sum.elim assign ext (ctx.wire_r i q)
      let a3 : Fin 3 → Bool := fun q => if hq : q.1 < ctx.deg_r i then a ⟨q.1, hq⟩ else false
      let xFull : Fin ν → Bool := mergeBits ctx.hs_le (natToBits s_exp (ctx.rootVertRow i).1) x_hi
      have hspec := hcirc_spec D (ctx.rootVertPos i) xFull a3 (hlocalDeg0 _)
      have hfun_eq : (fun p' : Fin (ctx.deg_r i) => a3 ⟨p'.1, lt_of_lt_of_le p'.2 (hlocalDeg0 _)⟩) = a := by
        funext p'; simp [a3, p'.2]
      rw [hfun_eq] at hspec; rw [hspec]
      have hbits_full : bitsToNat xFull = bitsToNat x_hi * S + (ctx.rootVertRow i).1 := by
        unfold xFull
        rw [bitsToNat_mergeBits, bitsToNat_natToBits (ctx.rootVertRow i).2]
      have hinp_eq :
          (fun j : Fin ℓ_tab =>
            if h1 : j.1 < nP then Nat.testBit (ctx.rootVertPos i).1 j.1
            else if h2 : j.1 < nP + s_exp then Nat.testBit (ctx.rootVertRow i).1 (j.1 - nP)
            else if h3 : j.1 < nP + ν then x_hi ⟨j.1 - (nP + s_exp), by omega⟩
            else if h4 : j.1 < nP + ν + w then
              (if bitsToNat x_hi * S + (ctx.rootVertRow i).1 < R
               then D (bitsToNat x_hi * S + (ctx.rootVertRow i).1) else 0).getLsbD (j.1 - (nP + ν))
            else
              let q := j.1 - (nP + ν + w)
              if hq : q < ctx.deg_r i then a ⟨q, hq⟩ else false) =
          (fun j : Fin ℓ_tab =>
            if h1 : j.1 < nP then Nat.testBit (ctx.rootVertPos i).1 j.1
            else if h2 : j.1 < nP + ν then xFull ⟨j.1 - nP, by omega⟩
            else if h3 : j.1 < nP + ν + w then
              (if bitsToNat xFull < R then D (bitsToNat xFull) else 0).getLsbD (j.1 - (nP + ν))
            else a3 ⟨j.1 - (nP + ν + w), by omega⟩) := by
        funext j
        have hs_eq : ctx.s_exp = s_exp := rfl
        by_cases h1 : j.1 < nP
        · simp only [h1, dite_true]
        · simp only [h1, dite_false]
          by_cases h2 : j.1 < nP + s_exp
          · have h2' : j.1 < nP + ν := by omega
            simp only [h2, h2', dite_true, xFull, mergeBits]
            have hlt : j.1 - nP < ctx.s_exp := by omega
            simp only [hlt, dite_true, natToBits]
          · simp only [h2, dite_false]
            by_cases h3 : j.1 < nP + ν
            · simp only [h3, dite_true, xFull, mergeBits]
              have hnot : ¬ (j.1 - nP < ctx.s_exp) := by omega
              simp only [hnot, dite_false]; congr 1; ext; dsimp only; omega
            · simp only [h3, dite_false]
              by_cases h4 : j.1 < nP + ν + w
              · simp only [h4, dite_true, hbits_full]
              · simp only [h4, dite_false, a3]
      dsimp only
      rw [hinp_eq]
  · intro v hv
    refine ⟨ctx.nonRootNet v hv, (ctx.nonRootNet_props v hv).1, (ctx.nonRootNet_props v hv).2.1,
      (ctx.nonRootNet_props v hv).2.2.1, (ctx.nonRootNet_props v hv).2.2.2,
      fun D x_hi => by simp [BktCtx.bktTable, hv]⟩

end SimpleOmega94.SpeedupBucketing

open SimpleOmega94 in
theorem solution :
    ∃ C_bkt : ℕ, 1 ≤ C_bkt ∧
      ∀ (p : ℕ) [Fact (Nat.Prime p)] (w : ℕ) (prog : RAMProgram)
        (T R s_exp u_unit : ℕ),
        1 ≤ w → 1 ≤ T → 1 ≤ R → R ≤ 2 ^ w →
        let ν : ℕ := Nat.clog 2 (R + 2 * T + 1)
        s_exp < ν → 1 ≤ u_unit →
        let S : ℕ := 2 ^ s_exp
        let μ : ℕ := ν - s_exp
        ∃ (H numEdges u : ℕ)
          (hH_pos : 1 ≤ H)
          (src dst : Fin numEdges → Fin H)
          (shift : Fin numEdges → (Fin μ → Bool))
          (localDeg : Fin H → ℕ)
          (localPort : ∀ v : Fin H, Fin (localDeg v) → Σ _e : Fin numEdges, Fin u × Bool)
          (localPort_valid : ∀ v p',
            let info := localPort v p'
            (info.2.2 = false → src info.1 = v) ∧ (info.2.2 = true → dst info.1 = v))
          (tableOf : (ℕ → BitVec w) → ∀ v : Fin H,
            (Fin μ → Bool) → (Fin (localDeg v) → Bool) → ZMod p),
          H ≤ C_bkt * (μ + 1) ∧
          H ≤ numEdges ∧
          numEdges ≤ C_bkt * (μ + 1) ∧
          1 ≤ u ∧
          u_unit ∣ u ∧
          u ≤ C_bkt * (prog.length + 1) * S * (w + ν + 1) ^ 4 + 2 * u_unit ∧
          (∀ v : Fin H,
            (Finset.univ.filter (fun e => src e = v)).card +
            (Finset.univ.filter (fun e => dst e = v)).card ≤ 3) ∧
          (∀ v : Fin H, localDeg v ≤ 3 * u) ∧
          (∀ v : Fin H, Function.Injective (localPort v)) ∧
          (∀ (D : ℕ → BitVec w), (∀ a, R ≤ a → D a = 0) →
            ({ mu := μ
               numPos := H
               numEdges := numEdges
               src := src
               dst := dst
               shift := shift
               width := fun _ => u
               localDeg := localDeg
               localPort := localPort
               localPort_valid := localPort_valid
               table := tableOf D } : MaskedNet (ZMod p)).value =
              ramAcceptCount p prog T D) ∧
          (let v0 : Fin H := ⟨0, hH_pos⟩
           ∃ (numPos0 nV_r nE_r : ℕ)
             (deg_r : Fin nV_r → ℕ)
             (wire_r : ∀ i : Fin nV_r, Fin (deg_r i) → Fin nE_r ⊕ Fin (localDeg v0))
             (hdeg_r : ∀ i : Fin nV_r, deg_r i ≤ 3)
             (hint_r : ∀ e : Fin nE_r,
               (Finset.univ.filter fun vp : Σ i : Fin nV_r, Fin (deg_r i) =>
                 wire_r vp.1 vp.2 = Sum.inl e).card ≤ 2)
             (hext_r : ∀ b : Fin (localDeg v0),
               (Finset.univ.filter fun vp : Σ i : Fin nV_r, Fin (deg_r i) =>
                 wire_r vp.1 vp.2 = Sum.inr b).card ≤ 1)
             (posOf : Fin nV_r → Fin numPos0)
             (rowOf : Fin nV_r → Fin S)
             (g_tab : ℕ)
             (in1 in2 : Fin g_tab → ℕ)
             (hin1 : ∀ i : Fin g_tab, in1 i < (Nat.clog 2 (numPos0 + 1) + ν + w + 3) + 1 + i.1)
             (hin2 : ∀ i : Fin g_tab, in2 i < (Nat.clog 2 (numPos0 + 1) + ν + w + 3) + 1 + i.1)
             (gateFn : Fin g_tab → Bool → Bool → Bool)
             (tabOut : Fin ((Nat.clog 2 (numPos0 + 1) + ν + w + 3) + 1 + g_tab)),
             numPos0 ≤ C_bkt * (prog.length + 1) * (w + ν + 1) ^ 4 ∧
             nV_r ≤ C_bkt * (prog.length + 1) * S * (w + ν + 1) ^ 4 ∧
             nE_r ≤ C_bkt * (prog.length + 1) * S * (w + ν + 1) ^ 4 ∧
             g_tab ≤ C_bkt * (prog.length + 1) ^ 2 * (w + ν + 1) ^ 8 ∧
             let nP := Nat.clog 2 (numPos0 + 1)
             let ℓ_tab := nP + ν + w + 3
             let circEval : (Fin ℓ_tab → Bool) → Fin (ℓ_tab + 1 + g_tab) → Bool := fun inp =>
               Fin.foldl g_tab
                 (fun wv i =>
                   Function.update wv ⟨ℓ_tab + 1 + i.1, by omega⟩
                     (gateFn i (wv ⟨in1 i, by have := hin1 i; omega⟩)
                               (wv ⟨in2 i, by have := hin2 i; omega⟩)))
                 (fun j => if h : j.1 < ℓ_tab then inp ⟨j.1, h⟩ else false)
             ∀ (D : ℕ → BitVec w) (x_hi : Fin μ → Bool),
               let D_bkt : Fin S → BitVec w := fun r =>
                 if bitsToNat x_hi * S + r.1 < R then D (bitsToNat x_hi * S + r.1) else 0
               let rootTab : ∀ i : Fin nV_r, (Fin (deg_r i) → Bool) → ZMod p := fun i a =>
                 let inp : Fin ℓ_tab → Bool := fun j =>
                   if h1 : j.1 < nP then Nat.testBit (posOf i).1 j.1
                   else if h2 : j.1 < nP + s_exp then Nat.testBit (rowOf i).1 (j.1 - nP)
                   else if h3 : j.1 < nP + ν then x_hi ⟨j.1 - (nP + s_exp), by omega⟩
                   else if h4 : j.1 < nP + ν + w then (D_bkt (rowOf i)).getLsbD (j.1 - (nP + ν))
                   else
                     let q := j.1 - (nP + ν + w)
                     if hq : q < deg_r i then a ⟨q, hq⟩ else false
                 if circEval inp tabOut then (1 : ZMod p) else 0
               ({ numVerts := nV_r
                  numIntEdges := nE_r
                  deg := deg_r
                  wire := wire_r
                  int_deg_le_two := hint_r
                  ext_deg_le_one := hext_r
                  table := rootTab } : TensorNet (ZMod p) (localDeg v0)).eval =
                 tableOf D v0 x_hi) ∧
          (∀ (v : Fin H) (_hv : v.1 ≠ 0),
            ∃ Nv : TensorNet (ZMod p) (localDeg v),
              Nv.isTrivalent ∧
              Nv.numVerts ≤ 2 * u ∧
              Nv.numIntEdges = 0 ∧
              (∀ i a, Nv.table i a = 0 ∨ Nv.table i a = 1) ∧
              ∀ (D : ℕ → BitVec w) (x_hi : Fin μ → Bool),
                Nv.eval = tableOf D v x_hi) :=
  SimpleOmega94.SpeedupBucketing.speedup_bucketing_proof
