-- Prove2me | solution 1 for IOM.caseB_prob_le
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T20:52:15.026811+00:00
-- url     : https://prove2.me/submissions/56fe2c22-da53-4c7a-b014-467fd1339673

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Theorems.hex_9d.hex_68.Thm_IOM_gcmPoly_irreducible
import Theorems.hex_d8.hex_12.Thm_IOM_ghash_nil_eq_sum
import Theorems.hex_ec.hex_ad.Thm_IOM_corollary_1
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Finite.List

set_option maxRecDepth 100000

namespace IOM.L2

open IOM

variable {α : Type*}

/-! ## chunks -/

/-- Specification of `toChunks`. -/
def ch (n : ℕ) (l : List α) : List (List α) :=
  if h : l = [] ∨ n = 0 then (if l = [] then [] else [l]) else l.take n :: ch n (l.drop n)
termination_by l.length
decreasing_by
  simp only [not_or] at h
  have : l ≠ [] := h.1
  have : 0 < l.length := List.length_pos_iff.mpr this
  simp; omega

theorem ch_eq (n : ℕ) (hn : 0 < n) (l : List α) (hl : l ≠ []) : ch n l = l.take n :: ch n (l.drop n) := by
  rw [ch]; simp [hl, hn.ne']

theorem ch_nil (n : ℕ) : ch n ([] : List α) = [] := by rw [ch]; simp

theorem go_eq (n : ℕ) (hn : 0 < n) (xs : List α) :
    ∀ (acc1 : Array α) (acc2 : Array (List α)), 0 < acc1.size → acc1.size ≤ n →
      List.toChunks.go n xs acc1 acc2 = acc2.toList ++ ch n (acc1.toList ++ xs) := by
  induction xs with
  | nil =>
    intro acc1 acc2 h1 h2
    simp only [List.toChunks.go, List.append_nil, Array.toList_push]
    have hne : acc1.toList ≠ [] := List.ne_nil_of_length_pos (by simpa using h1)
    rw [ch_eq n hn _ hne]
    have h3 : acc1.toList.length ≤ n := by simpa using h2
    rw [List.take_of_length_le h3, List.drop_of_length_le h3, ch_nil]
  | cons x xs ih =>
    intro acc1 acc2 h1 h2
    simp only [List.toChunks.go]
    by_cases hs : acc1.size = n
    · have hb : (acc1.size == n) = true := by simpa using hs
      simp only [hb, if_true]
      rw [ih _ _ (by simp) (by simp; omega)]
      have hne : acc1.toList ++ x :: xs ≠ [] := by simp
      rw [ch_eq n hn _ hne]
      have h3 : acc1.toList.length = n := by simpa using hs
      have e1 : (acc1.toList ++ x :: xs).take n = acc1.toList := by
        rw [List.take_append_of_le_length (by omega)]; exact List.take_of_length_le (le_of_eq h3)
      have h4 : (acc1.toList ++ x :: xs).drop n = x :: xs := by
        rw [List.drop_append_of_le_length (by omega)]; simp [h3]
      rw [e1, h4]; simp
    · have hb : (acc1.size == n) = false := by simpa using hs
      simp only [hb]
      have hsz : (acc1.push x).size ≤ n := by simp; omega
      rw [ih _ _ (by simp) hsz]
      simp

theorem toChunks_eq (n : ℕ) (hn : 0 < n) (l : List α) : l.toChunks n = ch n l := by
  cases l with
  | nil => simp [List.toChunks, ch_nil]
  | cons x xs =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    show List.toChunks.go (n+1) xs #[x] #[] = _
    rw [go_eq (n+1) hn xs _ _ (by simp) (by simp)]
    simp

theorem ch_spec (n : ℕ) (hn : 0 < n) : ∀ (m : ℕ) (l : List α), l.length = n * m →
    (ch n l).length = m ∧ (∀ c ∈ ch n l, c.length = n) ∧ (ch n l).flatten = l := by
  intro m
  induction m with
  | zero => intro l hl; simp at hl; subst hl; simp [ch_nil]
  | succ m ih =>
    intro l hl
    have hne : l ≠ [] := by intro h; subst h; simp at hl; omega
    rw [ch_eq n hn l hne]
    have hd : (l.drop n).length = n * m := by simp [hl, Nat.mul_succ]
    obtain ⟨h1, h2, h3⟩ := ih _ hd
    have ht : (l.take n).length = n := by simp [hl, Nat.mul_succ]
    refine ⟨by simp [h1], ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ht
      · exact h2 c hc
    · simp [h3]


/-! ## int, str, blocks -/

theorem foldl_int (l : Bits) (acc : ℕ) :
    l.foldl (fun acc b => 2 * acc + b.toNat) acc = acc * 2 ^ l.length + int l := by
  induction l generalizing acc with
  | nil => simp [int]
  | cons b t ih =>
    have h1 : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
      unfold int
      simp only [List.foldl_cons]
      rw [ih, ih]; simp
    rw [List.foldl_cons, ih, h1]; simp only [List.length_cons, pow_succ]
    have : 2 * acc * 2 ^ t.length = acc * (2 ^ t.length * 2) := by ring
    ring

theorem int_cons (b : Bool) (t : Bits) : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
  unfold int
  simp only [List.foldl_cons]
  rw [foldl_int]; simp [int]

theorem int_lt (l : Bits) : int l < 2 ^ l.length := by
  induction l with
  | nil => simp [int]
  | cons b t ih =>
    rw [int_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem int_testBit (l : Bits) : ∀ i (hi : i < l.length),
    (int l).testBit (l.length - 1 - i) = l[i] := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons b t ih =>
    intro i hi
    have hlt := int_lt t
    rw [int_cons, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlt]
    simp only [List.length_cons]
    cases i with
    | zero =>
      have : ¬ (t.length + 1 - 1 - 0 < t.length) := by omega
      rw [if_neg this]
      have : t.length + 1 - 1 - 0 - t.length = 0 := by omega
      rw [this]; cases b <;> simp
    | succ k =>
      have h1 : t.length + 1 - 1 - (k + 1) < t.length := by simp at hi; omega
      rw [if_pos h1]
      have := ih k (by simp at hi; omega)
      have e : t.length + 1 - 1 - (k + 1) = t.length - 1 - k := by omega
      have e' : t.length - (k + 1) = t.length - 1 - k := by omega
      simpa [e, e'] using this

theorem int_inj (a b : Bits) (hl : a.length = b.length) (h : int a = int b) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have e1 := int_testBit a i h1
  have e2 := int_testBit b i h2
  rw [← e1, ← e2, h, hl]

theorem length_str (ℓ a : ℕ) : (str ℓ a).length = ℓ := by simp [str]

theorem getElem_str (ℓ a i : ℕ) (hi : i < (str ℓ a).length) :
    (str ℓ a)[i] = a.testBit (ℓ - 1 - i) := by
  simp [str]

theorem int_str (ℓ a : ℕ) : int (str ℓ a) = a % 2 ^ ℓ := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases hk : k < ℓ
  · have h1 : ℓ - 1 - k < (str ℓ a).length := by rw [length_str]; omega
    have := int_testBit (str ℓ a) (ℓ - 1 - k) h1
    rw [length_str, getElem_str] at this
    have e : ℓ - 1 - (ℓ - 1 - k) = k := by omega
    rw [e] at this
    rw [this]; simp [hk]
  · have := int_lt (str ℓ a)
    rw [length_str] at this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hk]

theorem length_toBits (x : Block) : x.toBits.length = 128 := by unfold Block.toBits; exact List.length_ofFn

theorem getElem_toBits (x : Block) (i : ℕ) (hi : i < x.toBits.length) :
    x.toBits[i] = x.getMsbD i := by
  change (List.ofFn fun i : Fin 128 => x.getMsbD i)[i]'hi = _
  exact List.getElem_ofFn ..

theorem int_toBits (x : Block) : int x.toBits = x.toNat := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 128
  · have h1 : 127 - k < x.toBits.length := by rw [length_toBits]; omega
    have := int_testBit x.toBits (127 - k) h1
    rw [length_toBits, getElem_toBits, BitVec.getMsbD_eq_getLsbD] at this
    have e : 128 - 1 - (127 - k) = k := by omega
    rw [e] at this
    rw [this]
    have h128 : 127 - k < 128 := by omega
    simp [h128]
    rfl
  · have := int_lt x.toBits
    rw [length_toBits] at this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem ofBits_toBits (x : Block) : Block.ofBits x.toBits = x := by
  unfold Block.ofBits
  rw [int_toBits]; simp

theorem toBits_ofBits (X : Bits) (hX : X.length = 128) : (Block.ofBits X).toBits = X := by
  apply int_inj _ _ (by rw [length_toBits, hX])
  rw [int_toBits]
  unfold Block.ofBits
  simp only [BitVec.toNat_ofNat]
  have := int_lt X
  rw [hX] at this
  exact Nat.mod_eq_of_lt this

theorem toBits_inj (x y : Block) (h : x.toBits = y.toBits) : x = y := by
  rw [← ofBits_toBits x, h, ofBits_toBits]

/-! ## inc -/

theorem msb_len (X : Bits) (hX : X.length = 128) : (msb 96 X).length = 96 := by
  simp [msb, hX]

theorem lsb_len (X : Bits) (hX : X.length = 128) : (lsb 32 X).length = 32 := by
  simp [lsb, hX]

theorem msb_lsb (X : Bits) (hX : X.length = 128) : msb 96 X ++ lsb 32 X = X := by
  unfold msb lsb
  rw [hX]
  exact List.take_append_drop 96 X

theorem str_int (y : Bits) (hy : y.length = 32) : str 32 (int y) = y := by
  apply int_inj _ _ (by rw [length_str, hy])
  rw [int_str]
  have := int_lt y
  rw [hy] at this
  exact Nat.mod_eq_of_lt this

theorem msb_append (A B : Bits) (hA : A.length = 96) : msb 96 (A ++ B) = A := by
  simp [msb, hA]

theorem lsb_append (A B : Bits) (hB : B.length = 32) (hA : A.length = 96) : lsb 32 (A ++ B) = B := by
  unfold lsb
  simp [hA, hB]

theorem inc_iterate (X : Block) (k : ℕ) :
    inc^[k] X = Block.ofBits (msb 96 X.toBits ++
      str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)) := by
  have hA : (msb 96 X.toBits).length = 96 := msb_len _ (length_toBits X)
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id, Nat.add_zero]
    have := int_lt (lsb 32 X.toBits)
    rw [lsb_len _ (length_toBits X)] at this
    rw [Nat.mod_eq_of_lt this, str_int _ (lsb_len _ (length_toBits X)), msb_lsb _ (length_toBits X),
      ofBits_toBits]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold inc
    have hl : (msb 96 X.toBits ++ str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)).length = 128 := by
      simp [hA, length_str]
    rw [toBits_ofBits _ hl, msb_append _ _ hA, lsb_append _ _ (length_str _ _) hA, int_str]
    congr 3
    omega

/-! ## the collision set -/

/-! ## polynomials -/

open Polynomial

theorem coeff_toPoly (a : Block) (k : ℕ) :
    (toPoly a).coeff k = if k < 128 ∧ a.getMsbD k = true then 1 else 0 := by
  unfold toPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < 128
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · by_cases hb : a.getMsbD k = true <;> simp [hb, hk]
    · intro j _ hj
      have : k ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      by_cases hb : a.getMsbD j = true <;> simp [hb, Polynomial.coeff_X_pow, this]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hk]
    · intro j _
      have : k ≠ (j : ℕ) := by have := j.2; omega
      by_cases hb : a.getMsbD j = true <;> simp [hb, Polynomial.coeff_X_pow, this]

theorem toPoly_xor (a b : Block) : toPoly (a ^^^ b) = toPoly a + toPoly b := by
  ext k
  rw [Polynomial.coeff_add, coeff_toPoly, coeff_toPoly, coeff_toPoly, BitVec.getMsbD_xor]
  by_cases hk : k < 128
  · cases h1 : a.getMsbD k <;> cases h2 : b.getMsbD k <;> simp [hk] <;> decide
  · simp [hk]

theorem toPoly_zero : toPoly 0 = 0 := by
  ext k; rw [coeff_toPoly]; simp


theorem sum_testBit (c : ℕ → Bool) (n : ℕ) :
    ∀ j, (∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0).testBit j =
      (decide (j < n) && c (n - 1 - j)) := by
  induction n with
  | zero => intro j; simp
  | succ n ih =>
    have hs : (∑ i ∈ Finset.range (n + 1), if c i = true then 2 ^ (n + 1 - 1 - i) else 0) =
        2 * (∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0) +
          (if c n = true then 1 else 0) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      have : ∀ i ∈ Finset.range n, (if c i = true then 2 ^ (n + 1 - 1 - i) else 0) =
          2 * (if c i = true then 2 ^ (n - 1 - i) else 0) := by
        intro i hi
        have hi := Finset.mem_range.mp hi
        have : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
        rw [this, pow_succ]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl this]
      simp
    rw [hs]
    intro j
    cases j with
    | zero =>
      rw [Nat.testBit_zero]
      cases hc : c n <;> simp [hc, Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ]
      have : (2 * (∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0) +
          (if c n = true then 1 else 0)) / 2 =
          ∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0 := by
        split_ifs <;> omega
      rw [this, ih j]
      have e : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
      rw [e]
      by_cases h : j < n <;> simp [h]

theorem getMsbD_ofPoly (f : (ZMod 2)[X]) (i : ℕ) (hi : i < 128) :
    (ofPoly f).getMsbD i = decide (f.coeff i = 1) := by
  unfold ofPoly
  rw [BitVec.getMsbD_eq_getLsbD]
  simp only [BitVec.getLsbD_ofNat]
  have h1 := sum_testBit (fun i => decide (f.coeff i = 1)) 128 (127 - i)
  rw [← Fin.sum_univ_eq_sum_range (fun i => if decide (f.coeff i = 1) = true then 2 ^ (128 - 1 - i) else 0)] at h1
  simp only [decide_eq_true_eq] at h1
  have e : 128 - 1 - (127 - i) = i := by omega
  have e2 : (fun i : Fin 128 => if f.coeff i = 1 then 2 ^ (128 - 1 - (i : ℕ)) else 0) =
      (fun i : Fin 128 => if f.coeff i = 1 then 2 ^ (127 - (i : ℕ)) else 0) := by
    funext i; rfl
  rw [e2] at h1
  have h127 : 127 - i < 128 := by omega
  simp [hi, h127] at h1 ⊢
  rw [h1]
  simp
  rw [show 127 - (127 - i) = i by omega]


theorem zmod2_eq (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

theorem toPoly_ofPoly (f : (ZMod 2)[X]) (hf : f.degree < 128) : toPoly (ofPoly f) = f := by
  ext k
  rw [coeff_toPoly]
  by_cases hk : k < 128
  · rw [getMsbD_ofPoly f k hk]
    rcases zmod2_eq (f.coeff k) with h | h <;> simp [h, hk]
  · have : f.coeff k = 0 := by
      apply Polynomial.coeff_eq_zero_of_degree_lt
      refine lt_of_lt_of_le hf ?_
      exact_mod_cast (not_lt.mp hk)
    simp [hk, this]


/-! ## the field model -/

instance factIrr : Fact (Irreducible gcmPoly) := ⟨IOM.gcmPoly_irreducible⟩

abbrev K := AdjoinRoot gcmPoly

noncomputable def φ (a : Block) : K := AdjoinRoot.mk gcmPoly (toPoly a)

theorem gcmPoly_monic : gcmPoly.Monic := by
  unfold gcmPoly
  monicity!

theorem gcmPoly_natDegree : gcmPoly.natDegree = 128 := by
  unfold gcmPoly
  compute_degree!

theorem gcmPoly_degree : gcmPoly.degree = 128 := by
  rw [Polynomial.degree_eq_natDegree gcmPoly_monic.ne_zero, gcmPoly_natDegree]; rfl

theorem φ_xor (a b : Block) : φ (a ^^^ b) = φ a + φ b := by
  unfold φ; rw [toPoly_xor, map_add]

theorem φ_zero : φ 0 = 0 := by
  unfold φ; rw [toPoly_zero, map_zero]

theorem φ_inj (a b : Block) (h : φ a = φ b) : a = b := by
  unfold φ at h
  rw [AdjoinRoot.mk_eq_mk] at h
  have hd : (toPoly a - toPoly b).degree < gcmPoly.degree := by
    rw [gcmPoly_degree]
    have := (Polynomial.degree_lt_iff_coeff_zero (toPoly a - toPoly b) 128).mpr (by
      intro m hm
      have hm' : ¬ m < 128 := by omega
      rw [Polynomial.coeff_sub, coeff_toPoly, coeff_toPoly]; simp [hm'])
    simpa using this
  have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt h hd
  have h1 : toPoly a = toPoly b := sub_eq_zero.mp h0
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have := congrArg (fun p => p.coeff i) h1
  simp only [coeff_toPoly, hi, true_and] at this
  cases ha : a.getMsbD i <;> cases hb : b.getMsbD i <;> simp_all

theorem φ_ne_zero (a : Block) (h : a ≠ 0) : φ a ≠ 0 := by
  intro h0
  exact h (φ_inj a 0 (by rw [h0, φ_zero]))

theorem φ_gmul (a b : Block) : φ (gmul a b) = φ a * φ b := by
  unfold gmul φ
  have hd : ((toPoly a * toPoly b) %ₘ gcmPoly).degree < 128 := by
    have := Polynomial.degree_modByMonic_lt (toPoly a * toPoly b) gcmPoly_monic
    rwa [gcmPoly_degree] at this
  rw [toPoly_ofPoly _ hd]
  have : AdjoinRoot.mk gcmPoly ((toPoly a * toPoly b) %ₘ gcmPoly) =
      AdjoinRoot.mk gcmPoly (toPoly a * toPoly b) := by
    conv_rhs => rw [← Polynomial.modByMonic_add_div (toPoly a * toPoly b) gcmPoly]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  rw [this, map_mul]

theorem getMsbD_gone (k : ℕ) : gone.getMsbD k = decide (k = 0) := by
  by_cases hk : k = 0
  · subst hk; decide +kernel
  · unfold gone
    rw [BitVec.getMsbD_shiftLeft]
    simp [hk]

theorem φ_gone : φ gone = 1 := by
  unfold φ
  have : toPoly gone = 1 := by
    ext k
    rw [coeff_toPoly, Polynomial.coeff_one, getMsbD_gone]
    by_cases hk : k = 0 <;> simp [hk]
  rw [this, map_one]

theorem φ_gpow (L : Block) (k : ℕ) : φ (gpow L k) = φ L ^ k := by
  induction k with
  | zero => simp [gpow, φ_gone]
  | succ k ih =>
    unfold gpow at ih ⊢
    rw [Function.iterate_succ_apply', φ_gmul, ih, pow_succ, mul_comm]


/-! ## the hash polynomial -/

theorem sum_zipIdx {M : Type*} [AddCommMonoid M] {α : Type*} (l : List α) (f : α × ℕ → M) :
    (l.zipIdx.map f).sum = ∑ i : Fin l.length, f (l[i], (i : ℕ)) := by
  have : l.zipIdx = List.ofFn (fun i : Fin l.length => (l[i], (i : ℕ))) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  rw [this, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The polynomial `∑ φ(X[j]) T^(x-j)` over `K`. -/
noncomputable def Pl (l : List Bits) : K[X] :=
  ∑ i : Fin l.length, C (φ (Block.ofBits l[i])) * Polynomial.X ^ (l.length - (i : ℕ))

theorem φ_foldl (xs : List Block) (a : Block) :
    φ (xs.foldl (· ^^^ ·) a) = φ a + (xs.map φ).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x t ih => rw [List.foldl_cons, ih, φ_xor]; simp [add_assoc]

theorem φ_ghash_sum (L : Block) (l : List Bits) :
    φ ((l.zipIdx.map fun p => gmul (Block.ofBits p.1) (gpow L (l.length - p.2))).foldl
        (· ^^^ ·) 0) = (Pl l).eval (φ L) := by
  rw [φ_foldl, φ_zero, zero_add, List.map_map, Pl, Polynomial.eval_finsetSum]
  have : ((fun p : Bits × ℕ => φ (gmul (Block.ofBits p.1) (gpow L (l.length - p.2)))) ) =
      fun p => φ (Block.ofBits p.1) * φ L ^ (l.length - p.2) := by
    funext p; rw [φ_gmul, φ_gpow]
  have h2 : (List.map (φ ∘ fun p : Bits × ℕ => gmul (Block.ofBits p.1) (gpow L (l.length - p.2))) l.zipIdx) =
      List.map (fun p : Bits × ℕ => φ (Block.ofBits p.1) * φ L ^ (l.length - p.2)) l.zipIdx := by
    apply List.map_congr_left
    intro p _
    exact congrFun this p
  rw [h2, sum_zipIdx]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem coeff_Pl (l : List Bits) (k : ℕ) :
    (Pl l).coeff k = if h : 1 ≤ k ∧ k ≤ l.length then φ (Block.ofBits (l[l.length - k]'(by omega))) else 0 := by
  unfold Pl
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨l.length - k, by omega⟩]
    · simp; omega
    · intro j _ hj
      have : k ≠ l.length - (j : ℕ) := by
        intro e; apply hj; apply Fin.ext; simp; omega
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    have : k ≠ l.length - (j : ℕ) := by have := j.2; omega
    simp [this]


/-! ## the chunks of a nonce -/

theorem ch_getElem (n : ℕ) (hn : 0 < n) : ∀ (i : ℕ) (l : List α) (h : i < (ch n l).length),
    (ch n l)[i] = (l.drop (n * i)).take n := by
  intro i
  induction i with
  | zero =>
    intro l h
    have hne : l ≠ [] := by intro e; subst e; simp [ch_nil] at h
    simp [ch_eq n hn l hne]
  | succ i ih =>
    intro l h
    have hne : l ≠ [] := by intro e; subst e; simp [ch_nil] at h
    have h' := h
    simp only [ch_eq n hn l hne, List.length_cons] at h'
    simp only [ch_eq n hn l hne, List.getElem_cons_succ]
    rw [ih _ (by omega), List.drop_drop]
    congr 2
    rw [Nat.mul_succ]; omega

theorem len_le_blockLen (N : Bits) : N.length ≤ 128 * blockLen 128 N := by
  unfold blockLen
  have := Nat.le_ceil ((N.length : ℚ) / 128)
  have h2 : (N.length : ℚ) ≤ 128 * (⌈(N.length : ℚ) / 128⌉₊ : ℚ) := by
    rw [div_le_iff₀ (by norm_num)] at this; linarith
  exact_mod_cast h2

/-- The padded string of a nonce. -/
def T (N : Bits) : Bits := N ++ zeros (128 * blockLen 128 N - N.length) ++ str 128 N.length

/-- The chunks of a nonce. -/
def Xs (N : Bits) : List Bits := (T N).toChunks 128

theorem length_T (N : Bits) : (T N).length = 128 * (blockLen 128 N + 1) := by
  have := len_le_blockLen N
  simp only [T, List.length_append, zeros, List.length_replicate, length_str]
  omega

theorem Xs_eq (N : Bits) : Xs N = ch 128 (T N) := toChunks_eq 128 (by norm_num) _

theorem Xs_spec (N : Bits) :
    (Xs N).length = blockLen 128 N + 1 ∧ (∀ c ∈ Xs N, c.length = 128) ∧ (Xs N).flatten = T N := by
  rw [Xs_eq]
  exact ch_spec 128 (by norm_num) (blockLen 128 N + 1) (T N) (by rw [length_T])

theorem Xs_getElem (N : Bits) (i : ℕ) (h : i < (Xs N).length) :
    (Xs N)[i] = ((T N).drop (128 * i)).take 128 := by
  have : (Xs N)[i] = (ch 128 (T N))[i]'(by rw [← Xs_eq]; exact h) := by
    congr 1; exact Xs_eq N
  rw [this, ch_getElem 128 (by norm_num)]

theorem Xs_last (N : Bits) : (Xs N)[blockLen 128 N]'(by rw [(Xs_spec N).1]; omega) = str 128 N.length := by
  rw [Xs_getElem]
  have hl : (N ++ zeros (128 * blockLen 128 N - N.length)).length = 128 * blockLen 128 N := by
    have := len_le_blockLen N
    simp only [List.length_append, zeros, List.length_replicate]; omega
  unfold T
  rw [List.drop_left' hl, List.take_of_length_le (by rw [length_str])]


/-! ## the root bound -/

theorem φ_ghash (L : Block) (N : Bits) (hN : ValidNonce N) (h96 : N.length ≠ 96) :
    φ (ghash L [] N) = (Pl (Xs N)).eval (φ L) := by
  have h : ghash L [] N = ((Xs N).zipIdx.map fun p => gmul (Block.ofBits p.1)
      (gpow L ((Xs N).length - p.2))).foldl (· ^^^ ·) 0 := IOM.ghash_nil_eq_sum L N hN h96
  rw [h]
  exact φ_ghash_sum L (Xs N)

theorem natDegree_Pl (l : List Bits) : (Pl l).natDegree ≤ l.length := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_Pl, dif_neg (by omega)]

theorem coeff_Pl' (l : List Bits) (i : ℕ) (hi : i < l.length) :
    (Pl l).coeff (l.length - i) = φ (Block.ofBits l[i]) := by
  rw [coeff_Pl, dif_pos (by omega)]
  have e : l.length - (l.length - i) = i := by omega
  simp only [e]



/-! ## counters -/

theorem inc_msb (X : Block) (k : ℕ) : msb 96 (inc^[k] X).toBits = msb 96 X.toBits := by
  have hA : (msb 96 X.toBits).length = 96 := msb_len _ (length_toBits X)
  have hl : (msb 96 X.toBits ++ str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)).length = 128 := by
    simp [hA, length_str]
  rw [inc_iterate, toBits_ofBits _ hl, msb_append _ _ hA]

theorem inc_lsb (X : Block) (k : ℕ) :
    int (lsb 32 (inc^[k] X).toBits) = (int (lsb 32 X.toBits) + k) % 2 ^ 32 := by
  have hA : (msb 96 X.toBits).length = 96 := msb_len _ (length_toBits X)
  have hl : (msb 96 X.toBits ++ str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)).length = 128 := by
    simp [hA, length_str]
  rw [inc_iterate, toBits_ofBits _ hl, lsb_append _ _ (length_str _ _) hA, int_str, Nat.mod_mod]

theorem inc_iter_inj (k : ℕ) : Function.Injective (inc^[k] : Block → Block) := by
  intro X Y h
  have h1 := inc_msb X k
  have h2 := inc_msb Y k
  have h3 := inc_lsb X k
  have h4 := inc_lsb Y k
  rw [h] at h1 h3
  have e1 : msb 96 X.toBits = msb 96 Y.toBits := by rw [← h1, h2]
  have a := int_lt (lsb 32 X.toBits)
  have b := int_lt (lsb 32 Y.toBits)
  rw [lsb_len _ (length_toBits X)] at a
  rw [lsb_len _ (length_toBits Y)] at b
  have e2 : int (lsb 32 X.toBits) = int (lsb 32 Y.toBits) := by
    have : (int (lsb 32 X.toBits) + k) % 2 ^ 32 = (int (lsb 32 Y.toBits) + k) % 2 ^ 32 := by
      rw [← h3, ← h4]
    have := Nat.ModEq.add_right_cancel' k this
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at this
  have e3 : lsb 32 X.toBits = lsb 32 Y.toBits :=
    int_inj _ _ (by rw [lsb_len _ (length_toBits X), lsb_len _ (length_toBits Y)]) e2
  apply toBits_inj
  rw [← msb_lsb _ (length_toBits X), ← msb_lsb _ (length_toBits Y), e1, e3]

theorem ofBits_str_ne_zero (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 2 ^ 64 - 1) :
    Block.ofBits (str 128 n) ≠ 0 := by
  intro h
  unfold Block.ofBits at h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, int_str] at this
  have z : (0 : Block).toNat = 0 := by simp
  rw [Nat.mod_mod, z, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-! ## one GHASH against a constant -/

theorem ghash_const_bound (N : Bits) (hN : ValidNonce N) (h96 : N.length ≠ 96) (ℓN : ℕ)
    (hℓ : blockLen 128 N ≤ ℓN) (c : Block) :
    {L : Block | ghash L [] N ^^^ c = 0}.ncard ≤ ℓN + 1 := by
  classical
  set S : Set Block := {L : Block | ghash L [] N ^^^ c = 0} with hS
  set R : K[X] := Pl (Xs N) + Polynomial.C (φ c) with hR
  have hR0 : R ≠ 0 := by
    intro h0
    have hk := congrArg (fun p => p.coeff 1) h0
    simp only [Polynomial.coeff_zero] at hk
    rw [hR, Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega), add_zero] at hk
    obtain ⟨hl1, hc1, hf1⟩ := Xs_spec N
    have a1 := coeff_Pl' (Xs N) (blockLen 128 N) (by omega)
    have e1 : (Xs N).length - blockLen 128 N = 1 := by omega
    rw [e1] at a1
    rw [a1, Xs_last N] at hk
    exact φ_ne_zero _ (ofBits_str_ne_zero _ hN.1 (by have := hN.2; omega)) hk
  have hdeg : R.natDegree ≤ ℓN + 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hR, Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega), add_zero]
    have h1 := natDegree_Pl (Xs N)
    rw [(Xs_spec N).1] at h1
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have himg : φ '' S ⊆ ↑R.roots.toFinset := by
    rintro _ ⟨L, hL, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR0,
      Polynomial.IsRoot.def]
    have h1 : φ (ghash L [] N ^^^ c) = 0 := by
      have : ghash L [] N ^^^ c = 0 := hL
      rw [this, φ_zero]
    rw [φ_xor, φ_ghash L N hN h96] at h1
    rw [hR]
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    exact h1
  have hinj : Set.InjOn φ S := fun a _ b _ h => φ_inj a b h
  calc S.ncard = (φ '' S).ncard := hinj.ncard_image.symm
    _ ≤ (↑R.roots.toFinset : Set K).ncard :=
        Set.ncard_le_ncard himg (Finset.finite_toSet _)
    _ = R.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ R.roots.card := Multiset.toFinset_card_le _
    _ ≤ R.natDegree := Polynomial.card_roots' _
    _ ≤ ℓN + 1 := hdeg

theorem ncard_pre_le (N : Bits) (hN : ValidNonce N) (h96 : N.length ≠ 96) (ℓN : ℕ)
    (hℓ : blockLen 128 N ≤ ℓN) (f : Block → Block) (hf : Function.Injective f) (c : Block) :
    {L : Block | f (ghash L [] N) = c}.ncard ≤ ℓN + 1 := by
  by_cases hne : {L : Block | f (ghash L [] N) = c}.Nonempty
  · obtain ⟨L0, hL0⟩ := hne
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
      (ghash_const_bound N hN h96 ℓN hℓ (ghash L0 [] N))
    intro L hL
    have : f (ghash L [] N) = f (ghash L0 [] N) := by
      have h1 : f (ghash L [] N) = c := hL
      have h2 : f (ghash L0 [] N) = c := hL0
      rw [h1, h2]
    show ghash L [] N ^^^ ghash L0 [] N = 0
    rw [hf this]; simp
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp

theorem probL_le_of_ncard (P : Block → Prop) (n : ℕ) (h : {L : Block | P L}.ncard ≤ n) :
    probL P ≤ (n : ℝ) / 2 ^ 128 := by
  unfold probL
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem probL_mono (P Q : Block → Prop) (h : ∀ L, P L → Q L) : probL P ≤ probL Q := by
  unfold probL
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Set.ncard_le_ncard (fun L hL => h L hL) (Set.toFinite _)

theorem probL_zero (P : Block → Prop) (h : ∀ L, ¬ P L) : probL P = 0 := by
  have : {L : Block | P L} = ∅ := by ext L; simp [h L]
  unfold probL; rw [this]; simp

/-! ## 96-bit nonces -/

theorem initCounter_96 (L : Block) (N : Bits) (h : N.length = 96) :
    initCounter L N = Block.ofBits (N ++ zeros 31 ++ [true]) := by
  unfold initCounter; rw [if_pos h]

theorem len96 (N : Bits) (h : N.length = 96) : (N ++ zeros 31 ++ [true]).length = 128 := by
  simp [zeros, h]

theorem msb_96 (N : Bits) (h : N.length = 96) :
    msb 96 (Block.ofBits (N ++ zeros 31 ++ [true])).toBits = N := by
  rw [toBits_ofBits _ (len96 N h), List.append_assoc, msb_append _ _ h]

theorem both96 (L : Block) (N N' : Bits) (hne : N ≠ N') (h : N.length = 96) (h' : N'.length = 96)
    (j j' : ℕ) : inc^[j] (initCounter L N) ≠ inc^[j'] (initCounter L N') := by
  intro he
  have := congrArg (fun X => msb 96 X.toBits) he
  simp only [inc_msb, initCounter_96 L N h, initCounter_96 L N' h', msb_96 N h, msb_96 N' h'] at this
  exact hne this


theorem coll_event (N N' : Bits) (j j' : ℕ) (hj : j' ≤ j) (L : Block) :
    inc^[j] (ghash L [] N) = inc^[j'] (ghash L [] N') ↔ Coll L (j - j') N N' := by
  unfold Coll
  have e := @BitVec.xor_eq_zero_iff 128 (inc^[j - j'] (ghash L [] N)) (ghash L [] N')
  refine Iff.trans ?_ e.symm
  constructor
  · intro h
    apply inc_iter_inj j'
    rw [← Function.iterate_add_apply, Nat.add_comm, Nat.sub_add_cancel hj]
    exact h
  · intro h
    rw [← h, ← Function.iterate_add_apply, Nat.add_comm, Nat.sub_add_cancel hj]

theorem caseB_main (N N' : Bits) (hne : N ≠ N') (hN : ValidNonce N) (hN' : ValidNonce N')
    (ℓN j j' : ℕ) (hℓ : blockLen 128 N ≤ ℓN) (hℓ' : blockLen 128 N' ≤ ℓN)
    (hj : j ≤ 2 ^ 32 - 2) (hj' : j' ≤ 2 ^ 32 - 2) :
    (N.length = 96 → N'.length = 96 →
      probL (fun L => inc^[j] (initCounter L N) = inc^[j'] (initCounter L N')) = 0) ∧
    (N.length ≠ 96 → N'.length = 96 →
      probL (fun L => inc^[j] (initCounter L N) = inc^[j'] (initCounter L N')) ≤ (ℓN + 1) / 2 ^ 128) ∧
    (N.length = 96 → N'.length ≠ 96 →
      probL (fun L => inc^[j] (initCounter L N) = inc^[j'] (initCounter L N')) ≤ (ℓN + 1) / 2 ^ 128) ∧
    probL (fun L => inc^[j] (initCounter L N) = inc^[j'] (initCounter L N')) ≤
      2 ^ 22 * (ℓN + 1) / 2 ^ 128 := by
  have hpos : (1 : ℝ) ≤ 2 ^ 22 := by norm_num
  have hl : (0 : ℝ) ≤ ((ℓN : ℝ) + 1) / 2 ^ 128 := by positivity
  have hmono : ((ℓN : ℝ) + 1) / 2 ^ 128 ≤ 2 ^ 22 * (ℓN + 1) / 2 ^ 128 := by
    rw [mul_div_assoc]
    nlinarith
  have A1 : N.length = 96 → N'.length = 96 →
      probL (fun L => inc^[j] (initCounter L N) = inc^[j'] (initCounter L N')) = 0 :=
    fun h h' => probL_zero _ fun L => both96 L N N' hne h h' j j'
  have A2 : N.length ≠ 96 → N'.length = 96 →
      probL (fun L => inc^[j] (initCounter L N) = inc^[j'] (initCounter L N')) ≤ (ℓN + 1) / 2 ^ 128 := by
    intro h h'
    have := probL_le_of_ncard (fun L => inc^[j] (initCounter L N) = inc^[j'] (initCounter L N')) (ℓN + 1) (by
      have := ncard_pre_le N hN h ℓN hℓ (inc^[j]) (inc_iter_inj j) (inc^[j'] (initCounter 0 N'))
      convert this using 3
      simp only [initCounter, if_neg h, if_pos h'])
    simpa using this
  have A3 : N.length = 96 → N'.length ≠ 96 →
      probL (fun L => inc^[j] (initCounter L N) = inc^[j'] (initCounter L N')) ≤ (ℓN + 1) / 2 ^ 128 := by
    intro h h'
    have := probL_le_of_ncard (fun L => inc^[j] (initCounter L N) = inc^[j'] (initCounter L N')) (ℓN + 1) (by
      have := ncard_pre_le N' hN' h' ℓN hℓ' (inc^[j']) (inc_iter_inj j') (inc^[j] (initCounter 0 N))
      convert this using 3
      simp only [initCounter, if_neg h', if_pos h]
      exact funext fun L => propext eq_comm)
    simpa using this
  refine ⟨A1, A2, A3, ?_⟩
  by_cases h : N.length = 96 <;> by_cases h' : N'.length = 96
  · rw [A1 h h']; positivity
  · exact (A3 h h').trans hmono
  · exact (A2 h h').trans hmono
  · -- two GHASH nonces: Corollary 1
    have hini : ∀ M : Bits, ¬ M.length = 96 → ∀ L, initCounter L M = ghash L [] M := by
      intro M hM L; unfold initCounter; rw [if_neg hM]
    simp only [hini N h, hini N' h']
    by_cases hjj : j' ≤ j
    · refine le_trans (probL_mono _ (fun L => Coll L (j - j') N N') fun L hL =>
        (coll_event N N' j j' hjj L).1 hL) ?_
      exact IOM.corollary_1 (j - j') (by omega) N N' ℓN hne hN hN' h h' hℓ hℓ'
    · have hjj' : j ≤ j' := by omega
      refine le_trans (probL_mono _ (fun L => Coll L (j' - j) N' N) fun L hL =>
        (coll_event N' N j' j hjj' L).1 hL.symm) ?_
      exact IOM.corollary_1 (j' - j) (by omega) N' N ℓN hne.symm hN' hN h' h hℓ' hℓ

end IOM.L2

theorem solution (N N' : IOM.Bits) (hne : N ≠ N') (hN : IOM.ValidNonce N) (hN' : IOM.ValidNonce N')
    (ℓN j j' : ℕ) (hℓ : IOM.blockLen 128 N ≤ ℓN) (hℓ' : IOM.blockLen 128 N' ≤ ℓN)
    (hj : j ≤ 2 ^ 32 - 2) (hj' : j' ≤ 2 ^ 32 - 2) :
    (N.length = 96 → N'.length = 96 →
      IOM.probL (fun L => IOM.inc^[j] (IOM.initCounter L N) = IOM.inc^[j'] (IOM.initCounter L N')) = 0) ∧
    (N.length ≠ 96 → N'.length = 96 →
      IOM.probL (fun L => IOM.inc^[j] (IOM.initCounter L N) = IOM.inc^[j'] (IOM.initCounter L N')) ≤ (ℓN + 1) / 2 ^ 128) ∧
    (N.length = 96 → N'.length ≠ 96 →
      IOM.probL (fun L => IOM.inc^[j] (IOM.initCounter L N) = IOM.inc^[j'] (IOM.initCounter L N')) ≤ (ℓN + 1) / 2 ^ 128) ∧
    IOM.probL (fun L => IOM.inc^[j] (IOM.initCounter L N) = IOM.inc^[j'] (IOM.initCounter L N')) ≤
      2 ^ 22 * (ℓN + 1) / 2 ^ 128 :=
  IOM.L2.caseB_main N N' hne hN hN' ℓN j j' hℓ hℓ' hj hj'
