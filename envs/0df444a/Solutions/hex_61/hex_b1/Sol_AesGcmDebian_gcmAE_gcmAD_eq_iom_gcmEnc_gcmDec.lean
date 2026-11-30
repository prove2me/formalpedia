-- Prove2me | solution 1 for AesGcmDebian.gcmAE_gcmAD_eq_iom_gcmEnc_gcmDec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-28T20:48:37.714998+00:00
-- url     : https://prove2.me/submissions/4aac54eb-952f-4cb6-9d03-635a001d00f4

import Definitions.hex_42.hex_bb.Def_AesGcmDebian_IomBridge
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree

section
section
/-! # `Sp80038D.mul` is the product in GF(2)[X]/(p) (field facts shared with the GHASH proofs) -/

namespace AesGcmBridge

open AesGcmDebian
open Polynomial

noncomputable def polyOf (f : ℕ → Bool) (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n, if f i then X ^ i else 0

theorem polyOf_succ (f : ℕ → Bool) (n : ℕ) :
    polyOf f (n + 1) = polyOf f n + if f n then X ^ n else 0 := by
  simp [polyOf, Finset.sum_range_succ]

theorem coeff_polyOf (f : ℕ → Bool) (n j : ℕ) :
    (polyOf f n).coeff j = if j < n ∧ f j then 1 else 0 := by
  simp only [polyOf, finsetSum_coeff]
  have e : ∀ x, (if f x = true then (X ^ x : (ZMod 2)[X]).coeff j else 0) =
      if j = x then (if f j then 1 else 0) else 0 := by
    intro x; by_cases h : j = x <;> simp [h, coeff_X_pow]
  simp only [apply_ite (fun p : (ZMod 2)[X] => p.coeff j), coeff_zero, e, Finset.sum_ite_eq,
    Finset.mem_range]
  by_cases h : j < n <;> simp [h]

/-- The field element of a block (SP 800-38D bit order: `x_0` is the msb). -/
noncomputable def phi (v : BitVec 128) : (ZMod 2)[X] := polyOf v.getMsbD 128

theorem coeff_phi (v : BitVec 128) (j : ℕ) : (phi v).coeff j = if v.getMsbD j then 1 else 0 := by
  rw [phi, coeff_polyOf]
  by_cases h : j < 128
  · simp [h]
  · have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    simp [h, this]

theorem phi_xor (a b : BitVec 128) : phi (a ^^^ b) = phi a + phi b := by
  ext j; simp only [coeff_phi, coeff_add, BitVec.getMsbD_xor]
  cases a.getMsbD j <;> cases b.getMsbD j <;> decide

theorem two_eq_zero' : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

theorem phi_zero : phi 0#128 = 0 := by ext j; simp [coeff_phi]

noncomputable def Pgcm : (ZMod 2)[X] := X ^ 128 + X ^ 7 + X ^ 2 + X + 1

theorem Pgcm_eq : Pgcm = X ^ 128 + X ^ 7 + X ^ 2 + X + 1 := by unfold Pgcm; rfl

theorem phi_shr (v : BitVec 128) :
    phi (v >>> 1) + (if v.getLsbD 0 then X ^ 128 else 0) = X * phi v := by
  ext j
  rcases j with _ | j
  · have e0 : (if v.getLsbD 0 = true then (X ^ 128 : (ZMod 2)[X]) else 0).coeff 0 = 0 := by
      split <;> simp [coeff_X_pow]
    rw [coeff_add, e0]
    simp [coeff_phi, BitVec.getMsbD_ushiftRight]
  · rw [coeff_add, coeff_X_mul, coeff_phi, coeff_phi]
    simp only [BitVec.getMsbD_ushiftRight]
    by_cases h : j + 1 = 128
    · have hj : j = 127 := by omega
      subst hj
      have : v.getMsbD 127 = v.getLsbD 0 := by simp [BitVec.getMsbD_eq_getLsbD]
      rw [this]; cases hv : v.getLsbD 0 <;> simp [coeff_X_pow]
    · have e : (if v.getLsbD 0 = true then (X ^ 128 : (ZMod 2)[X]) else 0).coeff (j + 1) = 0 := by
        split <;> simp [coeff_X_pow, h]
      rw [e, add_zero]
      by_cases h2 : j + 1 < 128
      · simp [h2]
      · have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
        simp [this]

def Rc : BitVec 128 := 0xe1#128 <<< 120

theorem Rc_bits : ∀ j < 128, Rc.getMsbD j = (j == 0 || j == 1 || j == 2 || j == 7) := by decide

theorem phi_R : phi Rc = 1 + X + X ^ 2 + X ^ 7 := by
  ext j
  rw [coeff_phi]
  simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow]
  by_cases h : j < 128
  · rw [Rc_bits j h]
    by_cases h0 : j = 0
    · subst h0; decide
    by_cases h1 : j = 1
    · subst h1; decide
    by_cases h2 : j = 2
    · subst h2; decide
    by_cases h7 : j = 7
    · subst h7; decide
    simp [h0, h1, h2, h7, Ne.symm h1]
  · have : Rc.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    have h' : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 7 ∧ 1 ≠ j := by omega
    rw [this]; simp [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2]

theorem Rc_eq : Rc = Sp80038D.R := rfl

def vstep (v : BitVec 128) : BitVec 128 := if v.getLsbD 0 then (v >>> 1) ^^^ Rc else v >>> 1

theorem phi_vstep (v : BitVec 128) : phi (vstep v) = X * phi v + if v.getLsbD 0 then Pgcm else 0 := by
  have h := phi_shr v
  unfold vstep
  cases hv : v.getLsbD 0
  · simp only [hv] at h ⊢; simpa using h
  · simp only [hv, if_true] at h ⊢
    rw [phi_xor, phi_R, Pgcm_eq]
    generalize phi (v >>> 1) = a at h ⊢
    generalize phi v = b at h ⊢
    linear_combination h + (-X ^ 128) * two_eq_zero'

noncomputable abbrev ι := AdjoinRoot.mk Pgcm

theorem ι_P : ι Pgcm = 0 := AdjoinRoot.mk_self

theorem ι_vstep (v : BitVec 128) : ι (phi (vstep v)) = ι X * ι (phi v) := by
  rw [phi_vstep]; split <;> simp [ι_P]

theorem gmul_inv (A Y : BitVec 128) : ∀ k, k ≤ 128 →
    ι (phi ((List.range k).foldl (fun (zv : BitVec 128 × BitVec 128) i =>
      let (z, v) := zv
      (if A.getMsbD i then z ^^^ v else z,
       if v.getLsbD 0 then (v >>> 1) ^^^ Sp80038D.R else v >>> 1)) (0, Y)).1) =
      ι (polyOf A.getMsbD k) * ι (phi Y) ∧
    ι (phi ((List.range k).foldl (fun (zv : BitVec 128 × BitVec 128) i =>
      let (z, v) := zv
      (if A.getMsbD i then z ^^^ v else z,
       if v.getLsbD 0 then (v >>> 1) ^^^ Sp80038D.R else v >>> 1)) (0, Y)).2) =
      ι X ^ k * ι (phi Y) := by
  intro k
  induction k with
  | zero => intro; simp [polyOf, phi_zero]
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl _ _ (List.range k) = r at ih1 ih2 ⊢
    obtain ⟨z, v⟩ := r
    simp only at ih1 ih2 ⊢
    constructor
    · rw [polyOf_succ]
      split
      · rw [phi_xor, map_add, ih1, ih2, map_add, map_pow]; ring
      · rw [ih1, add_zero]
    · have := ι_vstep v
      unfold vstep at this; rw [← Rc_eq, this, ih2]; ring

theorem ι_mul (A Y : BitVec 128) :
    ι (phi (Sp80038D.mul A Y)) = ι (phi A) * ι (phi Y) :=
  (gmul_inv A Y 128 le_rfl).1


end AesGcmBridge

end
end

section
section
namespace AesGcmBridge

open AesGcmDebian Polynomial

/-! ## `gmul` is `mul` -/

theorem toPoly_eq (a : BitVec 128) : IOM.toPoly a = phi a := by
  unfold IOM.toPoly phi polyOf
  exact Fin.sum_univ_eq_sum_range (fun i => if a.getMsbD i = true then (X ^ i : (ZMod 2)[X]) else 0) 128

theorem gcmPoly_eq : IOM.gcmPoly = Pgcm := by
  rw [Pgcm_eq]; unfold IOM.gcmPoly; ring

theorem natDegree_phi (v : BitVec 128) : (phi v).natDegree ≤ 127 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro j hj
  rw [coeff_phi]
  have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
  simp [this]

theorem Pgcm_monic : Pgcm.Monic := by
  rw [Pgcm_eq]; monicity!

theorem natDegree_Pgcm : Pgcm.natDegree = 128 := by
  rw [Pgcm_eq]; compute_degree!

set_option maxRecDepth 20000 in
theorem ofPoly_phi (c : BitVec 128) : IOM.ofPoly (phi c) = c := by
  unfold IOM.ofPoly
  have hs : ∀ (f : ℕ → Bool) (n j : ℕ), j < n →
      (∑ i ∈ Finset.range n, if f i then 2 ^ (n - 1 - i) else 0).testBit j = f (n - 1 - j) := by
    intro f n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      have e : (∑ i ∈ Finset.range (n + 1), if f i then 2 ^ (n + 1 - 1 - i) else 0) =
          2 * (∑ i ∈ Finset.range n, if f i then 2 ^ (n - 1 - i) else 0) + (if f n then 1 else 0) := by
        rw [Finset.sum_range_succ, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          have : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
          rw [this, pow_succ]; split <;> ring
        · simp
      rw [e]
      cases j with
      | zero =>
        rw [Nat.testBit_zero]
        have : n + 1 - 1 - 0 = n := by omega
        rw [this]; cases f n <;> simp [Nat.add_mod]
      | succ j =>
        rw [Nat.testBit_succ]
        have : (2 * (∑ i ∈ Finset.range n, if f i then 2 ^ (n - 1 - i) else 0) +
            (if f n then 1 else 0)) / 2 = ∑ i ∈ Finset.range n, if f i then 2 ^ (n - 1 - i) else 0 := by
          split <;> omega
        rw [this, ih j (by omega)]
        congr 1; omega
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_ofNat]
  have e : (∑ i : Fin 128, if (phi c).coeff i = 1 then 2 ^ (127 - (i : ℕ)) else 0) =
      ∑ i ∈ Finset.range 128, if c.getMsbD i then 2 ^ (128 - 1 - i) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if c.getMsbD i = true then 2 ^ (128 - 1 - i) else 0)]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_phi]
    cases c.getMsbD i <;> simp
  rw [e, hs _ 128 j hj, BitVec.getMsbD_eq_getLsbD]
  have h1 : 128 - 1 - j < 128 := by omega
  have h2 : 128 - 1 - (128 - 1 - j) = j := by omega
  simp [hj, h1, h2]

theorem gmul_eq (a b : BitVec 128) : IOM.gmul a b = Sp80038D.mul a b := by
  unfold IOM.gmul
  rw [toPoly_eq, toPoly_eq, gcmPoly_eq]
  have h := ι_mul a b
  rw [← map_mul] at h
  have h' : phi (Sp80038D.mul a b) %ₘ Pgcm = (phi a * phi b) %ₘ Pgcm :=
    modByMonic_eq_of_dvd_sub Pgcm_monic (AdjoinRoot.mk_eq_mk.mp h)
  have hd : (phi (Sp80038D.mul a b)).degree < Pgcm.degree := by
    apply degree_lt_degree
    have := natDegree_phi (Sp80038D.mul a b)
    rw [natDegree_Pgcm]; omega
  rw [← h', (modByMonic_eq_self_iff Pgcm_monic).mpr hd, ofPoly_phi]

theorem mul_comm' (a b : BitVec 128) : Sp80038D.mul a b = Sp80038D.mul b a := by
  have h : ι (phi (Sp80038D.mul a b)) = ι (phi (Sp80038D.mul b a)) := by
    rw [ι_mul, ι_mul, mul_comm]
  have e : ∀ c : BitVec 128, (phi c) %ₘ Pgcm = phi c := by
    intro c
    refine (modByMonic_eq_self_iff Pgcm_monic).mpr (degree_lt_degree ?_)
    have := natDegree_phi c
    rw [natDegree_Pgcm]; omega
  have h' := modByMonic_eq_of_dvd_sub Pgcm_monic (AdjoinRoot.mk_eq_mk.mp h)
  rw [e, e] at h'
  have := congrArg IOM.ofPoly h'
  rwa [ofPoly_phi, ofPoly_phi] at this

/-! ## bit strings of byte strings -/

theorem bits_nil : bitsOfBytes [] = [] := rfl

theorem bits_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    bitsOfBytes (b :: bs) = (List.ofFn fun i : Fin 8 => b.getMsbD i) ++ bitsOfBytes bs := by
  simp [bitsOfBytes]

theorem bits_append (a b : List (BitVec 8)) : bitsOfBytes (a ++ b) = bitsOfBytes a ++ bitsOfBytes b := by
  simp [bitsOfBytes]

theorem bits_length (bs : List (BitVec 8)) : (bitsOfBytes bs).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b t ih => rw [bits_cons]; simp [ih]; omega

theorem bits_getElem? (bs : List (BitVec 8)) (i : ℕ) :
    (bitsOfBytes bs)[i]? = (bs[i / 8]?).map fun b => b.getMsbD (i % 8) := by
  induction bs generalizing i with
  | nil => simp [bits_nil]
  | cons b t ih =>
    rw [bits_cons]
    by_cases h : i < 8
    · rw [List.getElem?_append_left (by simpa using h)]
      have h1 : i / 8 = 0 := by omega
      have h2 : i % 8 = i := by omega
      rw [h1, h2, List.getElem?_eq_getElem (by simpa using h), List.getElem_ofFn]
      simp
    · rw [List.getElem?_append_right (by simpa using h)]
      have h1 : i / 8 = (i - 8) / 8 + 1 := by omega
      have h2 : i % 8 = (i - 8) % 8 := by omega
      rw [List.length_ofFn, ih, h1, h2, List.getElem?_cons_succ]

theorem bits_take (n : ℕ) (bs : List (BitVec 8)) : bitsOfBytes (bs.take n) = (bitsOfBytes bs).take (8 * n) := by
  induction bs generalizing n with
  | nil => simp [bits_nil]
  | cons b t ih =>
    cases n with
    | zero => simp [bits_nil]
    | succ n =>
      rw [List.take_succ_cons, bits_cons, bits_cons, ih, List.take_append,
        List.take_of_length_le (l := List.ofFn fun i : Fin 8 => b.getMsbD i) (by simp)]
      simp only [List.length_ofFn]
      rw [show 8 * (n + 1) - 8 = 8 * n by omega]

theorem byte_inj {a b : BitVec 8} (h : (List.ofFn fun i : Fin 8 => a.getMsbD i) =
    (List.ofFn fun i : Fin 8 => b.getMsbD i)) : a = b := by
  have h' := List.ofFn_injective h
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  exact congrFun h' ⟨i, hi⟩

theorem bits_inj : ∀ {a b : List (BitVec 8)}, bitsOfBytes a = bitsOfBytes b → a = b
  | [], [], _ => rfl
  | [], b :: t, h => by
      have := congrArg List.length h
      rw [bits_length, bits_length] at this; simp at this
  | b :: t, [], h => by
      have := congrArg List.length h
      rw [bits_length, bits_length] at this; simp at this
  | a :: s, b :: t, h => by
      rw [bits_cons, bits_cons] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
      rw [byte_inj h1, bits_inj h2]

theorem bits_xor (a b : List (BitVec 8)) :
    IOM.xorBits (bitsOfBytes a) (bitsOfBytes b) = bitsOfBytes (Fips197.xorBytes a b) := by
  induction a generalizing b with
  | nil => simp [IOM.xorBits, Fips197.xorBytes, bits_nil]
  | cons x s ih =>
    cases b with
    | nil => simp [IOM.xorBits, Fips197.xorBytes, bits_nil]
    | cons y t =>
      have e : Fips197.xorBytes (x :: s) (y :: t) = (x ^^^ y) :: Fips197.xorBytes s t := rfl
      rw [e, bits_cons, bits_cons, bits_cons, ← ih]
      unfold IOM.xorBits
      rw [List.zipWith_append (by simp)]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp at h2
        simp [h2]

theorem bits_zeros (n : ℕ) : bitsOfBytes (List.replicate n 0) = IOM.zeros (8 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, bits_cons, ih]
    unfold IOM.zeros
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, ← List.replicate_append_replicate]
    congr 1

/-! ## integers and blocks -/

theorem int_append_singleton (l : IOM.Bits) (b : Bool) : IOM.int (l ++ [b]) = 2 * IOM.int l + b.toNat := by
  simp [IOM.int, List.foldl_append]

theorem int_append (a b : IOM.Bits) : IOM.int (a ++ b) = IOM.int a * 2 ^ b.length + IOM.int b := by
  induction b using List.reverseRecOn with
  | nil => simp [IOM.int]
  | append_singleton l x ih =>
    rw [← List.append_assoc, int_append_singleton, int_append_singleton, ih, List.length_append,
      List.length_singleton, pow_succ]
    ring

theorem int_testBit (l : IOM.Bits) (j : ℕ) :
    (IOM.int l).testBit j = if h : j < l.length then l[l.length - 1 - j]'(by omega) else false := by
  induction l using List.reverseRecOn generalizing j with
  | nil => simp [IOM.int]
  | append_singleton l b ih =>
    rw [int_append_singleton]
    cases j with
    | zero =>
      have h : 0 < (l ++ [b]).length := by simp
      rw [dif_pos h, Nat.testBit_zero]
      have e : (l ++ [b]).length - 1 - 0 = l.length := by simp
      simp only [e]
      simp
      cases b <;> simp [Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ]
      have : (2 * IOM.int l + b.toNat) / 2 = IOM.int l := by cases b <;> simp <;> omega
      rw [this, ih]
      by_cases h : j < l.length
      · have h' : j + 1 < (l ++ [b]).length := by simp; omega
        rw [dif_pos h, dif_pos h']
        have e : (l ++ [b]).length - 1 - (j + 1) = l.length - 1 - j := by simp; omega
        simp only [e]
        rw [List.getElem_append_left (by omega)]
      · have h' : ¬ j + 1 < (l ++ [b]).length := by simp; omega
        rw [dif_neg h, dif_neg h']

theorem int_byte : ∀ b : BitVec 8, IOM.int (List.ofFn fun i : Fin 8 => b.getMsbD i) = b.toNat := by
  decide

theorem int_bits_append_singleton (bs : List (BitVec 8)) (b : BitVec 8) :
    IOM.int (bitsOfBytes (bs ++ [b])) = 2 ^ 8 * IOM.int (bitsOfBytes bs) + b.toNat := by
  rw [bits_append, int_append, bits_cons, bits_nil, List.append_nil, int_byte, List.length_ofFn]
  ring

theorem block_eq (bs : List (BitVec 8)) : Sp80038D.blockOfBytes bs = IOM.Block.ofBits (bitsOfBytes bs) := by
  unfold IOM.Block.ofBits
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    have e : Sp80038D.blockOfBytes (l ++ [b]) =
        (Sp80038D.blockOfBytes l <<< 8) ||| b.setWidth 128 := by
      simp [Sp80038D.blockOfBytes, List.foldl_append]
    rw [e, ih, int_bits_append_singleton]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
      BitVec.getLsbD_ofNat, Nat.testBit_two_pow_mul_add _ b.isLt]
    by_cases h : i < 8
    · rw [if_pos h]
      simp [hi, h, BitVec.getLsbD]
    · rw [if_neg h]
      have h' : i - 8 < 128 := by omega
      have hb : b.getLsbD i = false := BitVec.getLsbD_of_ge b i (by omega)
      simp [hi, h, h', hb]

theorem toBits_length (x : BitVec 128) : (IOM.Block.toBits x).length = 128 := by
  unfold IOM.Block.toBits; exact List.length_ofFn

theorem toBits_getElem (x : BitVec 128) (i : ℕ) (h : i < (IOM.Block.toBits x).length) :
    (IOM.Block.toBits x)[i] = x.getMsbD i := by
  unfold IOM.Block.toBits; exact List.getElem_ofFn _

theorem toBits_ofBits (l : IOM.Bits) (hl : l.length = 128) :
    IOM.Block.toBits (IOM.Block.ofBits l) = l := by
  apply List.ext_getElem
  · rw [toBits_length, hl]
  · intro i h1 h2
    rw [toBits_getElem]
    have hi : i < 128 := by omega
    unfold IOM.Block.ofBits
    rw [BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_ofNat, int_testBit]
    have h3 : 128 - 1 - i < l.length := by omega
    have h4 : 128 - 1 - i < 128 := by omega
    have e : l.length - 1 - (128 - 1 - i) = i := by omega
    simp [hi, h3, h4, e]

theorem toBits_block (bs : List (BitVec 8)) (h : bs.length = 16) :
    IOM.Block.toBits (Sp80038D.blockOfBytes bs) = bitsOfBytes bs := by
  rw [block_eq, toBits_ofBits]
  rw [bits_length, h]

theorem bytes_length (v : BitVec 128) : (Sp80038D.bytesOfBlock v).length = 16 := by
  simp [Sp80038D.bytesOfBlock]

theorem bits_bytes (v : BitVec 128) : bitsOfBytes (Sp80038D.bytesOfBlock v) = IOM.Block.toBits v := by
  apply List.ext_getElem?
  intro i
  rw [bits_getElem?]
  by_cases h : i < 128
  · have h1 : i / 8 < 16 := by omega
    rw [List.getElem?_eq_getElem (l := IOM.Block.toBits v) (by rw [toBits_length]; exact h), toBits_getElem]
    have e : (Sp80038D.bytesOfBlock v)[i / 8]? = some (v.extractLsb' (8 * (15 - i / 8)) 8) := by
      simp [Sp80038D.bytesOfBlock, h1]
    rw [e, Option.map_some]
    congr 1
    have h2 : i % 8 < 8 := by omega
    have h3 : 8 - 1 - i % 8 < 8 := by omega
    have e2 : 8 * (15 - i / 8) + (8 - 1 - i % 8) = 128 - 1 - i := by omega
    simp [BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_extractLsb', h, h2, h3, e2]
  · rw [List.getElem?_eq_none (l := IOM.Block.toBits v) (by rw [toBits_length]; omega),
      List.getElem?_eq_none (by rw [bytes_length]; omega)]
    rfl

theorem toBits_xor (a b : BitVec 128) :
    IOM.Block.toBits (a ^^^ b) = IOM.xorBits (IOM.Block.toBits a) (IOM.Block.toBits b) := by
  apply List.ext_getElem
  · simp [IOM.xorBits, toBits_length]
  · intro i h1 h2
    simp only [IOM.xorBits, List.getElem_zipWith, toBits_getElem, BitVec.getMsbD_xor]

/-! ## AES output length -/

theorem getD_word (w : List (List (BitVec 8))) (i : ℕ) (hi : i < w.length) (hw : ∀ x ∈ w, x.length = 4) :
    (w.getD i []).length = 4 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hw _ (List.getElem_mem hi)

theorem keyExpansion_spec (key : List (BitVec 8)) (hk : Fips197.KeyLenOk key.length) :
    (Fips197.keyExpansion key).length = 4 * (key.length / 4 + 6) + 4 ∧
      ∀ x ∈ Fips197.keyExpansion key, x.length = 4 := by
  have h4 : key.length = 4 * (key.length / 4) := by rcases hk with h | h | h <;> omega
  have hnk : 4 ≤ key.length / 4 := by rcases hk with h | h | h <;> omega
  unfold Fips197.keyExpansion
  simp only
  generalize hn : key.length / 4 = nk at *
  have h0 : ((List.range nk).map fun i => (key.drop (4 * i)).take 4).length = nk ∧
      ∀ x ∈ (List.range nk).map (fun i => (key.drop (4 * i)).take 4), x.length = 4 := by
    refine ⟨by simp, ?_⟩
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp; omega
  generalize (List.range nk).map (fun i => (key.drop (4 * i)).take 4) = w0 at *
  have step : ∀ m, ∀ f : List (List (BitVec 8)) → ℕ → List (List (BitVec 8)),
      (∀ w k, w.length = nk + k → (∀ x ∈ w, x.length = 4) →
        (f w k).length = nk + (k + 1) ∧ ∀ x ∈ f w k, x.length = 4) →
      ((List.range m).foldl f w0).length = nk + m ∧ ∀ x ∈ (List.range m).foldl f w0, x.length = 4 := by
    intro m f hf
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hf _ _ ih.1 ih.2
  have e : 4 * (nk + 6) + 4 = nk + (4 * (nk + 6) + 4 - nk) := by omega
  refine (fun h => And.intro (h.1.trans e.symm) h.2) (step _ _ ?_)
  intro w k hl hw
  refine ⟨by simp [hl]; omega, ?_⟩
  intro x hx
  rw [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hw x hx
  have hlast : (w.getLastD []).length = 4 := by
    have hne : w ≠ [] := by intro h; subst h; simp at hl; omega
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
    exact hw _ (List.getLast_mem hne)
  have hprev : (w.getD (nk + k - nk) []).length = 4 := getD_word w _ (by omega) hw
  have hlast' : (w.getLast?.getD []).length = 4 := by rwa [← List.getLastD_eq_getLast?]
  unfold Fips197.xorBytes
  rw [List.length_zipWith, hprev]
  split
  · simp [Fips197.subWord, Fips197.rotWord, Fips197.rcon]; omega
  · split
    · simp [Fips197.subWord]; omega
    · omega

theorem flatten_length4 (w : List (List (BitVec 8))) (hw : ∀ x ∈ w, x.length = 4) :
    w.flatten.length = 4 * w.length := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatten_cons, List.length_append, ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)),
      hw a List.mem_cons_self, List.length_cons]
    omega

theorem encrypt_length (key inp : List (BitVec 8)) (hk : Fips197.KeyLenOk key.length) :
    (Fips197.encrypt key inp).length = 16 := by
  obtain ⟨h1, h2⟩ := keyExpansion_spec key hk
  have h3 := flatten_length4 _ h2
  rw [h1] at h3
  unfold Fips197.encrypt Fips197.cipher Fips197.expandedKey Fips197.rounds
  simp only
  unfold Fips197.xorBytes
  rw [List.length_zipWith, List.length_take, List.length_drop, h3]
  simp [Fips197.shiftRows]
  omega

theorem aes_E (key : List (BitVec 8)) (hk : Fips197.KeyLenOk key.length) (v : BitVec 128) :
    IOM.Block.toBits (aesBlock key v) =
      bitsOfBytes (Fips197.encrypt key (Sp80038D.bytesOfBlock v)) := by
  unfold aesBlock
  rw [toBits_block _ (encrypt_length _ _ hk)]

theorem aes_zero (key : List (BitVec 8)) : aesBlock key 0 = Sp80038D.hashKey key := by
  have : Sp80038D.bytesOfBlock 0 = List.replicate 16 0 := by decide
  unfold aesBlock Sp80038D.hashKey
  rw [this]

/-! ## inc -/

theorem inc_eq (v : BitVec 128) : IOM.inc v = Sp80038D.inc32 v := by
  unfold IOM.inc
  have hl : (IOM.msb 96 (IOM.Block.toBits v) ++ IOM.str 32 ((IOM.int (IOM.lsb 32 (IOM.Block.toBits v)) + 1) % 2 ^ 32)).length = 128 := by
    simp [IOM.msb, IOM.str, toBits_length]
  have hint : IOM.int (IOM.lsb 32 (IOM.Block.toBits v)) = v.toNat % 2 ^ 32 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [int_testBit, Nat.testBit_mod_two_pow]
    have hlen : (IOM.lsb 32 (IOM.Block.toBits v)).length = 32 := by simp [IOM.lsb, toBits_length]
    by_cases h : j < 32
    · rw [dif_pos (by omega)]
      simp only [IOM.lsb, List.getElem_drop, toBits_getElem, List.length_drop, toBits_length]
      have e : 128 - 32 + (128 - (128 - 32) - 1 - j) = 128 - 1 - j := by omega
      rw [e, BitVec.getMsbD_eq_getLsbD]
      have h1 : 128 - 1 - j < 128 := by omega
      have e2 : 128 - 1 - (128 - 1 - j) = j := by omega
      simp [h, h1, e2, BitVec.getLsbD]
    · rw [dif_neg (by omega)]
      simp [h]
  rw [hint]
  rw [hint] at hl
  have key : ∀ X : IOM.Bits, X.length = 128 → ∀ w : BitVec 128, X = (IOM.Block.toBits w) → IOM.Block.ofBits X = w := by
    intro X _ w h
    subst h
    apply BitVec.eq_of_getMsbD_eq
    intro i hi
    have h2 := toBits_ofBits (IOM.Block.toBits w) (toBits_length w)
    have := congrArg (fun l => l[i]?) h2
    rw [List.getElem?_eq_getElem (by rw [toBits_length]; exact hi),
      List.getElem?_eq_getElem (by rw [toBits_length]; exact hi), toBits_getElem, toBits_getElem] at this
    exact Option.some.inj this
  refine key _ hl _ ?_
  apply List.ext_getElem
  · rw [hl, toBits_length]
  · intro i h1 h2
    have hi : i < 128 := by omega
    rw [toBits_getElem]
    have hm : (IOM.msb 96 (IOM.Block.toBits v)).length = 96 := by simp [IOM.msb, toBits_length]
    have hc : (0xffffffff#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 32 - 1) := by decide
    have hbit : ∀ k, k < 128 → (0xffffffff#128 : BitVec 128).getLsbD k = decide (k < 32) := by
      intro k hk
      rw [hc, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
      simp [hk]
    have h3 : 128 - 1 - i < 128 := by omega
    unfold Sp80038D.inc32
    rw [BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and,
      BitVec.getLsbD_not, hbit _ h3]
    by_cases h : i < 96
    · rw [List.getElem_append_left (by omega)]
      simp only [IOM.msb, List.getElem_take, toBits_getElem]
      have : ¬ (128 - 1 - i < 32) := by omega
      simp [hi, h3, this, BitVec.getMsbD_eq_getLsbD]
    · rw [List.getElem_append_right (by omega)]
      have h4 : 128 - 1 - i < 32 := by omega
      simp only [IOM.str, List.getElem_ofFn, hm]
      have e : 32 - 1 - (i - 96) = 128 - 1 - i := by omega
      rw [e, Nat.testBit_mod_two_pow]
      have e2 : (v.toNat % 2 ^ 32 + 1).testBit (128 - 1 - i) = (v.toNat % 2 ^ 32 + 1).testBit (128 - 1 - i) := rfl
      have : ((v.toNat % 2 ^ 32 + 1) % 2 ^ 32) = ((v + 1).toNat % 2 ^ 32) := by
        rw [BitVec.toNat_add]
        have : (1#128 : BitVec 128).toNat = 1 := by decide
        rw [show (1 : BitVec 128).toNat = 1 from this]
        rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 32 ∣ 2 ^ 128)]
        omega
      have t := congrArg (fun n => n.testBit (128 - 1 - i)) this
      simp only [Nat.testBit_mod_two_pow, h4, decide_true, Bool.true_and] at t
      simp only [h4, decide_true, Bool.true_and, h3, Bool.not_true, Bool.and_false, Bool.false_or,
        Bool.and_true, t]
      simp [hi, BitVec.getLsbD]

/-! ## lengths and chunks -/

theorem blockLen_bits (bs : List (BitVec 8)) : IOM.blockLen 128 (bitsOfBytes bs) = (bs.length + 15) / 16 := by
  unfold IOM.blockLen
  rw [bits_length]
  rcases Nat.eq_zero_or_pos bs.length with h | h
  · simp [h]
  rw [Nat.ceil_eq_iff (by omega)]
  have h1 : 16 * ((bs.length + 15) / 16 - 1) < bs.length := by omega
  have h2 : bs.length ≤ 16 * ((bs.length + 15) / 16) := by omega
  have h3 : 1 ≤ (bs.length + 15) / 16 := by omega
  generalize (bs.length + 15) / 16 = m at *
  generalize bs.length = n at *
  have c1 : (16 : ℚ) * ((m : ℚ) - 1) < n := by
    have : ((16 * (m - 1) : ℕ) : ℚ) < n := by exact_mod_cast h1
    push_cast [h3] at this; linarith
  have c2 : (n : ℚ) ≤ 16 * m := by exact_mod_cast h2
  push_cast [h3]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

theorem pad_bits (bs : List (BitVec 8)) :
    bitsOfBytes bs ++ IOM.zeros (128 * IOM.blockLen 128 (bitsOfBytes bs) - (bitsOfBytes bs).length) =
      bitsOfBytes (Sp80038D.zeroPad16 bs) := by
  unfold Sp80038D.zeroPad16
  rw [bits_append, bits_zeros, blockLen_bits, bits_length]
  congr 2
  omega

theorem str_bits (x : ℕ) : IOM.str 64 x = bitsOfBytes (Sp80038D.be64 x) := by
  have hl : (Sp80038D.be64 x).length = 8 := by simp [Sp80038D.be64]
  apply List.ext_getElem?
  intro i
  rw [bits_getElem?]
  by_cases h : i < 64
  · have h1 : i / 8 < 8 := by omega
    have e : (Sp80038D.be64 x)[i / 8]? = some (BitVec.ofNat 8 (x / 256 ^ (7 - i / 8))) := by
      simp [Sp80038D.be64, h1]
    rw [e, Option.map_some]
    unfold IOM.str
    rw [List.getElem?_eq_getElem (by simpa using h), List.getElem_ofFn]
    congr 1
    have h2 : i % 8 < 8 := by omega
    have h3 : 8 - 1 - i % 8 < 8 := by omega
    have e2 : (256 : ℕ) ^ (7 - i / 8) = 2 ^ (8 * (7 - i / 8)) := by
      rw [pow_mul]; norm_num
    rw [BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_ofNat, e2, Nat.testBit_div_two_pow]
    have e3 : 8 - 1 - i % 8 + 8 * (7 - i / 8) = 64 - 1 - i := by omega
    simp [h2, h3, e3]
  · rw [List.getElem?_eq_none (by simp [IOM.str]; omega), List.getElem?_eq_none (by omega)]
    rfl

/-- Specification of `chunks16`: the recursion. -/
theorem chunks16_nil : Sp80038D.chunks16 [] = [] := rfl

theorem chunks16_cons (bs : List (BitVec 8)) (h : bs ≠ []) :
    Sp80038D.chunks16 bs = bs.take 16 :: Sp80038D.chunks16 (bs.drop 16) := by
  have hp : 0 < bs.length := List.length_pos_iff.mpr h
  unfold Sp80038D.chunks16
  have e : (bs.length + 15) / 16 = ((bs.drop 16).length + 15) / 16 + 1 := by
    rw [List.length_drop]; omega
  rw [e, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, List.drop_drop]
  rw [show 16 * i.succ = 16 + 16 * i by omega]

theorem go_spec {α : Type*} (n : ℕ) (xs : List α) :
    ∀ (acc1 : Array α) (acc2 : Array (List α)) (r : List α → List (List α)),
      (r [] = []) → (∀ l : List α, l ≠ [] → r l = l.take n :: r (l.drop n)) →
      0 < acc1.size → acc1.size ≤ n → List.toChunks.go n xs acc1 acc2 = acc2.toList ++ r (acc1.toList ++ xs) := by
  induction xs with
  | nil =>
    intro acc1 acc2 r r0 r1 h1 h2
    simp only [List.toChunks.go, List.append_nil, Array.toList_push]
    have hne : acc1.toList ≠ [] := List.ne_nil_of_length_pos (by simpa using h1)
    have h3 : acc1.toList.length ≤ n := by simpa using h2
    rw [r1 _ hne, List.take_of_length_le h3, List.drop_of_length_le h3, r0]
  | cons x xs ih =>
    intro acc1 acc2 r r0 r1 h1 h2
    simp only [List.toChunks.go]
    by_cases hs : acc1.size = n
    · have hb : (acc1.size == n) = true := by simpa using hs
      simp only [hb, if_true]
      rw [ih _ _ r r0 r1 (by simp) (by simp; omega)]
      have hne : acc1.toList ++ x :: xs ≠ [] := by simp
      rw [r1 _ hne]
      have h3 : acc1.toList.length = n := by simpa using hs
      rw [List.take_left' h3, List.drop_left' h3]; simp
    · have hb : (acc1.size == n) = false := by simpa using hs
      simp only [hb]
      have hsz : (acc1.push x).size ≤ n := by simp; omega
      rw [if_neg (by simp), ih _ _ r r0 r1 (by simp) hsz]
      simp

theorem toChunks_bits (bs : List (BitVec 8)) :
    (bitsOfBytes bs).toChunks 128 = (Sp80038D.chunks16 bs).map bitsOfBytes := by
  let r : IOM.Bits → List IOM.Bits := fun l =>
    (List.range ((l.length + 127) / 128)).map fun i => (l.drop (128 * i)).take 128
  have r0 : r [] = [] := rfl
  have r1 : ∀ l : IOM.Bits, l ≠ [] → r l = l.take 128 :: r (l.drop 128) := by
    intro l h
    have hp : 0 < l.length := List.length_pos_iff.mpr h
    have e : (l.length + 127) / 128 = ((l.drop 128).length + 127) / 128 + 1 := by
      rw [List.length_drop]; omega
    simp only [r]
    rw [e, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, List.drop_drop]
    rw [show 128 * i.succ = 128 + 128 * i by omega]
  have h1 : ∀ l : IOM.Bits, l.toChunks 128 = r l := by
    intro l
    cases l with
    | nil => rfl
    | cons x xs =>
      show List.toChunks.go 128 xs #[x] #[] = _
      rw [go_spec 128 xs _ _ r r0 r1 (by simp) (by simp)]
      simp
  rw [h1]
  simp only [r, Sp80038D.chunks16, List.map_map]
  have e : ((bitsOfBytes bs).length + 127) / 128 = (bs.length + 15) / 16 := by
    rw [bits_length]; omega
  rw [e]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  rw [bits_take]
  have : ∀ (k : ℕ) (l : List (BitVec 8)), bitsOfBytes (l.drop k) = (bitsOfBytes l).drop (8 * k) := by
    intro k l
    induction l generalizing k with
    | nil => simp [bits_nil]
    | cons b t ih =>
      cases k with
      | zero => simp
      | succ k =>
        rw [List.drop_succ_cons, ih, bits_cons, List.drop_append,
          List.drop_of_length_le (l := List.ofFn fun i : Fin 8 => b.getMsbD i) (by simp)]
        simp only [List.length_ofFn, List.nil_append]
        rw [show 8 * (k + 1) - 8 = 8 * k by omega]
  rw [this]
  rw [show 8 * (16 * i) = 128 * i by omega]

/-! ## GHASH -/

theorem ghash_eq (L : BitVec 128) (A C : List (BitVec 8)) :
    IOM.ghash L (bitsOfBytes A) (bitsOfBytes C) =
      Sp80038D.ghashBytes L (Sp80038D.zeroPad16 A ++ Sp80038D.zeroPad16 C ++
        Sp80038D.be64 (8 * A.length) ++ Sp80038D.be64 (8 * C.length)) := by
  unfold IOM.ghash Sp80038D.ghashBytes Sp80038D.ghash
  simp only
  have e : bitsOfBytes A ++ IOM.zeros (128 * IOM.blockLen 128 (bitsOfBytes A) - (bitsOfBytes A).length) ++
        bitsOfBytes C ++ IOM.zeros (128 * IOM.blockLen 128 (bitsOfBytes C) - (bitsOfBytes C).length) ++
        IOM.str 64 (bitsOfBytes A).length ++ IOM.str 64 (bitsOfBytes C).length =
      bitsOfBytes (Sp80038D.zeroPad16 A ++ Sp80038D.zeroPad16 C ++
        Sp80038D.be64 (8 * A.length) ++ Sp80038D.be64 (8 * C.length)) := by
    rw [bits_append, bits_append, bits_append, ← pad_bits A, ← pad_bits C, ← str_bits, ← str_bits,
      bits_length, bits_length]
    simp only [List.append_assoc]
  rw [e, toChunks_bits, List.foldl_map, List.foldl_map]
  apply List.foldl_ext
  intro Y c _
  rw [gmul_eq, ← block_eq, mul_comm']

theorem counter_eq (key iv : List (BitVec 8)) :
    IOM.initCounter (aesBlock key 0) (bitsOfBytes iv) = Sp80038D.preCounter key iv := by
  unfold IOM.initCounter Sp80038D.preCounter
  rw [aes_zero, bits_length]
  by_cases h : iv.length = 12
  · rw [if_pos (by omega), if_pos h, block_eq, bits_append]
    have : bitsOfBytes [0, 0, 0, 1] = IOM.zeros 31 ++ [true] := by decide
    rw [this, List.append_assoc]
  · rw [if_neg (by omega), if_neg h]
    have := ghash_eq (Sp80038D.hashKey key) [] iv
    rw [bits_nil] at this
    rw [this]
    have e1 : Sp80038D.zeroPad16 [] = [] := rfl
    have e2 : Sp80038D.be64 (8 * ([] : List (BitVec 8)).length) = List.replicate 8 0 := by decide
    rw [e1, e2, List.nil_append]

/-! ## counter mode -/

def ks (key : List (BitVec 8)) (icb : BitVec 128) (i : ℕ) : List (BitVec 8) :=
  Fips197.encrypt key (Sp80038D.bytesOfBlock (Sp80038D.inc32^[i] icb))

theorem gctr_fold (key : List (BitVec 8)) (hk : Fips197.KeyLenOk key.length) :
    ∀ (m : ℕ) (X acc : List (BitVec 8)) (icb : BitVec 128), (X.length + 15) / 16 = m →
      ((Sp80038D.chunks16 X).foldl (fun (acc : List (BitVec 8) × BitVec 128) Xi =>
        (acc.1 ++ Fips197.xorBytes Xi (Fips197.encrypt key (Sp80038D.bytesOfBlock acc.2)),
          Sp80038D.inc32 acc.2)) (acc, icb)).1 =
      acc ++ Fips197.xorBytes X ((List.range m).map (ks key icb)).flatten := by
  intro m
  induction m with
  | zero =>
    intro X acc icb h
    have : X = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    simp [chunks16_nil, Fips197.xorBytes]
  | succ m ih =>
    intro X acc icb h
    have hne : X ≠ [] := by intro e; subst e; simp at h
    rw [chunks16_cons X hne, List.foldl_cons, ih _ _ _ (by rw [List.length_drop]; omega),
      List.append_assoc]
    congr 1
    have e : ((List.range (m + 1)).map (ks key icb)).flatten =
        ks key icb 0 ++ ((List.range m).map (ks key (Sp80038D.inc32 icb))).flatten := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
      rfl
    rw [e]
    have e0 : ks key icb 0 = Fips197.encrypt key (Sp80038D.bytesOfBlock icb) := rfl
    have hl : (ks key icb 0).length = 16 := encrypt_length _ _ hk
    rw [← e0]
    generalize ks key icb 0 = k0 at *
    generalize ((List.range m).map (ks key (Sp80038D.inc32 icb))).flatten = rest
    unfold Fips197.xorBytes
    by_cases h16 : 16 ≤ X.length
    · conv_rhs => rw [← List.take_append_drop 16 X]
      rw [List.zipWith_append (by rw [List.length_take, hl]; omega)]
    · have h1 : X.take 16 = X := List.take_of_length_le (by omega)
      have h2 : X.drop 16 = [] := List.drop_of_length_le (by omega)
      rw [h1, h2, List.zipWith_nil_left, List.append_nil]
      have z : ∀ (a b c : List (BitVec 8)), a.length ≤ b.length →
          List.zipWith (· ^^^ ·) a (b ++ c) = List.zipWith (· ^^^ ·) a b := by
        intro a
        induction a with
        | nil => simp
        | cons x s ih =>
          intro b c h
          cases b with
          | nil => simp at h
          | cons y t => simp [ih t c (by simpa using h)]
      rw [z _ _ _ (by omega)]

theorem gctr_eq (key : List (BitVec 8)) (hk : Fips197.KeyLenOk key.length) (icb : BitVec 128)
    (X : List (BitVec 8)) :
    Sp80038D.gctr key icb X =
      Fips197.xorBytes X ((List.range ((X.length + 15) / 16)).map (ks key icb)).flatten := by
  unfold Sp80038D.gctr
  rw [gctr_fold key hk _ X [] icb rfl, List.nil_append]

theorem ctr_xor (key : List (BitVec 8)) (hk : Fips197.KeyLenOk key.length) (J : BitVec 128)
    (X : List (BitVec 8)) :
    IOM.xorBits (bitsOfBytes X) (IOM.msb (bitsOfBytes X).length
      ((IOM.ctr (aesBlock key) J (IOM.blockLen 128 (bitsOfBytes X))).map IOM.Block.toBits).flatten) =
    bitsOfBytes (Sp80038D.gctr key (Sp80038D.inc32 J) X) := by
  have e : ((IOM.ctr (aesBlock key) J (IOM.blockLen 128 (bitsOfBytes X))).map IOM.Block.toBits).flatten =
      bitsOfBytes ((List.range ((X.length + 15) / 16)).map (ks key (Sp80038D.inc32 J))).flatten := by
    rw [blockLen_bits]
    unfold IOM.ctr bitsOfBytes
    rw [List.flatMap_def, List.map_flatten, List.flatten_flatten, List.map_map, List.map_map,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    have hi : IOM.inc = Sp80038D.inc32 := funext inc_eq
    simp only [Function.comp, aes_E key hk, hi, ks, Function.iterate_succ_apply]
    rw [bitsOfBytes, List.flatMap_def]
  rw [e, gctr_eq key hk]
  have t : ∀ (a b : IOM.Bits), IOM.xorBits a (IOM.msb a.length b) = IOM.xorBits a b := by
    intro a b
    induction a generalizing b with
    | nil => simp [IOM.xorBits]
    | cons x s ih =>
      cases b with
      | nil => simp [IOM.xorBits, IOM.msb]
      | cons y u =>
        have := ih u
        simp only [IOM.xorBits, IOM.msb] at this ⊢
        rw [List.length_cons, List.take_succ_cons, List.zipWith_cons_cons, List.zipWith_cons_cons, this]
  rw [t, bits_xor]

/-! ## tag -/

theorem tag_eq (key iv A C : List (BitVec 8)) (hk : Fips197.KeyLenOk key.length) :
    IOM.Block.toBits (aesBlock key (IOM.initCounter (aesBlock key 0) (bitsOfBytes iv)) ^^^
        IOM.ghash (aesBlock key 0) (bitsOfBytes A) (bitsOfBytes C)) =
      bitsOfBytes (Sp80038D.tagBlock key iv A C) := by
  rw [counter_eq, aes_zero, ghash_eq]
  unfold Sp80038D.tagBlock
  simp only
  generalize Sp80038D.ghashBytes _ _ = S
  rw [toBits_xor, aes_E key hk, gctr_eq key hk]
  have h1 : ((Sp80038D.bytesOfBlock S).length + 15) / 16 = 1 := by rw [bytes_length]
  rw [h1, ← bits_bytes S, ← bits_xor]
  have e : ((List.range 1).map (ks key (Sp80038D.preCounter key iv))).flatten =
      Fips197.encrypt key (Sp80038D.bytesOfBlock (Sp80038D.preCounter key iv)) := by
    simp [ks]
  rw [e]
  unfold IOM.xorBits
  rw [List.zipWith_comm]
  congr 1
  funext a b
  exact Bool.xor_comm _ _

theorem tag_length (key iv A C : List (BitVec 8)) (hk : Fips197.KeyLenOk key.length) :
    (Sp80038D.tagBlock key iv A C).length = 16 := by
  have h := congrArg List.length (tag_eq key iv A C hk)
  rw [toBits_length, bits_length] at h
  omega

theorem msb_tag (key iv A C : List (BitVec 8)) (hk : Fips197.KeyLenOk key.length) (t : ℕ) :
    IOM.msb (8 * t) (IOM.Block.toBits (aesBlock key (IOM.initCounter (aesBlock key 0) (bitsOfBytes iv)) ^^^
        IOM.ghash (aesBlock key 0) (bitsOfBytes A) (bitsOfBytes C))) =
      bitsOfBytes ((Sp80038D.tagBlock key iv A C).take t) := by
  rw [tag_eq key iv A C hk, bits_take]; rfl

theorem lengths_iff (iv C A : List (BitVec 8)) :
    Sp80038D.LengthsOk iv C A ↔
      (1 ≤ (bitsOfBytes iv).length ∧ (bitsOfBytes iv).length ≤ 2 ^ 64 - 1 ∧
        (bitsOfBytes A).length ≤ 2 ^ 64 - 1 ∧ (bitsOfBytes C).length ≤ 128 * (2 ^ 32 - 2)) := by
  unfold Sp80038D.LengthsOk
  simp only [bits_length]
  have e1 : (2 : ℕ) ^ 39 - 256 = 128 * (2 ^ 32 - 2) := by norm_num
  rw [e1]
  omega

theorem main (key iv A : List (BitVec 8)) (t : Nat)
    (hk : Fips197.KeyLenOk key.length) (ht : t ≤ 16) :
    (∀ P : List (BitVec 8), Sp80038D.LengthsOk iv P A →
      IOM.gcmEnc (8 * t) (aesBlock key) (bitsOfBytes iv) (bitsOfBytes A) (bitsOfBytes P) =
        (bitsOfBytes (Sp80038D.gcmAE key iv P A t).1, bitsOfBytes (Sp80038D.gcmAE key iv P A t).2)) ∧
    (∀ C T : List (BitVec 8), Sp80038D.LengthsOk iv C A →
      IOM.gcmDec (8 * t) (aesBlock key) (bitsOfBytes iv) (bitsOfBytes A) (bitsOfBytes C)
          (bitsOfBytes T) =
        (Sp80038D.gcmAD key iv C A T t).map bitsOfBytes) ∧
    (∀ C T : List (BitVec 8), ¬ Sp80038D.LengthsOk iv C A →
      IOM.gcmDec (8 * t) (aesBlock key) (bitsOfBytes iv) (bitsOfBytes A) (bitsOfBytes C)
          (bitsOfBytes T) = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P _
    unfold IOM.gcmEnc Sp80038D.gcmAE
    dsimp only
    have hC := ctr_xor key hk (IOM.initCounter (aesBlock key 0) (bitsOfBytes iv)) P
    rw [hC, msb_tag key iv A _ hk t, counter_eq]
  · intro C T h
    unfold IOM.gcmDec Sp80038D.gcmAD
    rw [if_neg (not_not_intro ((lengths_iff iv C A).mp h))]
    dsimp only
    have hC := ctr_xor key hk (IOM.initCounter (aesBlock key 0) (bitsOfBytes iv)) C
    rw [hC, msb_tag key iv A C hk t, counter_eq]
    have hlen : ((Sp80038D.tagBlock key iv A C).take t).length = t := by
      rw [List.length_take, tag_length key iv A C hk]; omega
    by_cases hT : (Sp80038D.tagBlock key iv A C).take t = T
    · have hl : T.length = t := by rw [← hT]; exact hlen
      rw [if_neg (not_not_intro (by rw [hT])), if_pos ⟨hl, hT⟩]
      rfl
    · rw [if_pos (fun e => hT (bits_inj e).symm), if_neg (fun h => hT h.2)]
      rfl
  · intro C T h
    unfold IOM.gcmDec
    rw [if_pos (fun c => h ((lengths_iff iv C A).mpr c))]

end AesGcmBridge

namespace AesGcmDebian
alias gcmAE_gcmAD_eq_iom_gcmEnc_gcmDec_dev := AesGcmBridge.main
end AesGcmDebian

end
end

section
open AesGcmDebian

theorem solution (key iv A : List (BitVec 8)) (t : Nat)
    (hk : Fips197.KeyLenOk key.length) (ht : t ≤ 16) :
    (∀ P : List (BitVec 8), Sp80038D.LengthsOk iv P A →
      IOM.gcmEnc (8 * t) (aesBlock key) (bitsOfBytes iv) (bitsOfBytes A) (bitsOfBytes P) =
        (bitsOfBytes (Sp80038D.gcmAE key iv P A t).1, bitsOfBytes (Sp80038D.gcmAE key iv P A t).2)) ∧
    (∀ C T : List (BitVec 8), Sp80038D.LengthsOk iv C A →
      IOM.gcmDec (8 * t) (aesBlock key) (bitsOfBytes iv) (bitsOfBytes A) (bitsOfBytes C)
          (bitsOfBytes T) =
        (Sp80038D.gcmAD key iv C A T t).map bitsOfBytes) ∧
    (∀ C T : List (BitVec 8), ¬ Sp80038D.LengthsOk iv C A →
      IOM.gcmDec (8 * t) (aesBlock key) (bitsOfBytes iv) (bitsOfBytes A) (bitsOfBytes C)
          (bitsOfBytes T) = none) := by
  exact AesGcmDebian.gcmAE_gcmAD_eq_iom_gcmEnc_gcmDec_dev key iv A t hk ht

end
