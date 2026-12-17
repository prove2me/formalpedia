-- Prove2me | solution 1 for FbddLow.flat_sparse_witness_unary_sparse_bits_complete_and_cost
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-17T07:29:22.925056+00:00
-- url     : https://prove2.me/submissions/8d83d2cb-b575-49aa-bb77-519321264ae1

import Definitions.hex_7b.hex_2d.Def_FbddLow_BinaryBounded
import Definitions.hex_e8.hex_94.Def_FbddLow_BinaryBridge
import Definitions.hex_e6.hex_22.Def_FbddLow_BinaryCap
import Definitions.hex_b8.hex_d8.Def_FbddLow_BinaryCell
import Definitions.hex_f6.hex_c0.Def_FbddLow_BinaryField
import Definitions.hex_1f.hex_32.Def_FbddLow_BinaryFinal
import Definitions.hex_3e.hex_bb.Def_FbddLow_BinaryFlat
import Definitions.hex_8d.hex_0a.Def_FbddLow_BinaryGraph
import Definitions.hex_9d.hex_73.Def_FbddLow_BinaryGreedy
import Definitions.hex_53.hex_0f.Def_FbddLow_BinaryGrid
import Definitions.hex_74.hex_2a.Def_FbddLow_BinaryIndex
import Definitions.hex_e6.hex_40.Def_FbddLow_BinaryInputBound
import Definitions.hex_84.hex_ac.Def_FbddLow_BinaryLeast
import Definitions.hex_bc.hex_3b.Def_FbddLow_BinaryMask
import Definitions.hex_af.hex_5a.Def_FbddLow_BinaryMemo
import Definitions.hex_68.hex_f6.Def_FbddLow_BinaryOps
import Definitions.hex_49.hex_6c.Def_FbddLow_BinaryParseBound
import Definitions.hex_c7.hex_52.Def_FbddLow_BinaryPolynomial
import Definitions.hex_2c.hex_c9.Def_FbddLow_BinaryPrepare
import Definitions.hex_5f.hex_f7.Def_FbddLow_BinaryQuery
import Definitions.hex_77.hex_01.Def_FbddLow_BinaryStorage
import Definitions.hex_47.hex_6e.Def_FbddLow_BinaryWitness
import Definitions.hex_ff.hex_6a.Def_FbddLow_BitCost
import Definitions.hex_1a.hex_88.Def_FbddLow_BitEncoding
import Definitions.hex_6f.hex_3a.Def_FbddLow_BitFinish
import Definitions.hex_79.hex_4b.Def_FbddLow_BitLookup
import Definitions.hex_28.hex_6f.Def_FbddLow_BitNodeDecode
import Definitions.hex_f3.hex_62.Def_FbddLow_BitOneHot
import Definitions.hex_ca.hex_44.Def_FbddLow_BitRaw
import Definitions.hex_a5.hex_d7.Def_FbddLow_BitRawAlgorithm
import Definitions.hex_51.hex_54.Def_FbddLow_BitRawDecode
import Definitions.hex_be.hex_4c.Def_FbddLow_BitRawFlat
import Definitions.hex_d2.hex_e1.Def_FbddLow_BitResidue
import Definitions.hex_44.hex_40.Def_FbddLow_BitScanValidator
import Definitions.hex_8c.hex_6d.Def_FbddLow_BitSetDecode
import Definitions.hex_cc.hex_a5.Def_FbddLow_BitSubset
import Definitions.hex_ba.hex_67.Def_FbddLow_BitThreshold
import Definitions.hex_7d.hex_bd.Def_FbddLow_BitThresholdFlat
import Definitions.hex_40.hex_a2.Def_FbddLow_BitValidator
import Definitions.hex_97.hex_9f.Def_FbddLow_ClampedRawFlat
import Definitions.hex_84.hex_92.Def_FbddLow_GreedyFromPublic
import Definitions.hex_ab.hex_52.Def_FbddLow_InstrumentedScan
import Definitions.hex_40.hex_15.Def_FbddLow_MemoAlgorithm
import Definitions.hex_6b.hex_49.Def_FbddLow_MemoTable
import Definitions.hex_54.hex_d0.Def_FbddLow_NatTable
import Definitions.hex_d7.hex_3e.Def_FbddLow_Oracle
import Definitions.hex_23.hex_31.Def_FbddLow_Proof
import Definitions.hex_cd.hex_36.Def_FbddLow_Restricted
import Definitions.hex_46.hex_0d.Def_FbddLow_SeparateFromPublic
import Definitions.hex_68.hex_db.Def_FbddLow_UnarySparseBitsFlat
import Definitions.hex_f2.hex_fd.Def_FbddLow_ZeroGreedy
import Definitions.hex_84.hex_e4.Def_P10SparseResult
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_20.hex_16.Thm_P10SparseModuloSeparationTheorem
import Theorems.hex_88.hex_f5.Thm_P10ZeroGreedyExtractionTheorem




@[expose] public section

namespace FbddLow.BinaryStorage







theorem fieldToBit_zero : fieldToBit 0 = false := by decide

theorem fieldToBit_add (a b : SparseBDD.F) :
    fieldToBit (a + b) = (fieldToBit a != fieldToBit b) := by
  fin_cases a <;> fin_cases b <;> decide

theorem fieldToBit_ne_zero (a : SparseBDD.F) :
    fieldToBit a = decide (a ≠ 0) := by
  fin_cases a <;> decide



theorem rowBits_getElem (row : Array SparseBDD.F) (i : ℕ) :
    ((rowBits row)[i]?).getD false = fieldToBit (row.getD i 0) := by
  simp [rowBits, Array.getD_eq_getD_getElem?, List.getElem?_map]
  cases row[i]? <;> simp [fieldToBit_zero]









end FbddLow.BinaryStorage




@[expose] public section

namespace FbddLow.BinaryStorage

open FbddLow.BinaryOps



theorem doubleIndexTrace_value (k : ℕ) (bit : Bool) :
    (doubleIndexTrace (oneHotIndex k) bit).1 = oneHotIndex (2 * k + bitValue bit) := by
  induction k with
  | zero => cases bit <;> rfl
  | succ k ih =>
      have hk : oneHotIndex (k + 1) = false :: oneHotIndex k := by
        simp [oneHotIndex, List.replicate_succ]
      have htwo : 2 * (k + 1) + bitValue bit = (2 * k + bitValue bit) + 2 := by omega
      rw [hk, doubleIndexTrace, ih, htwo]
      simp [oneHotIndex, List.replicate_succ]

theorem doubleIndexTrace_cost_le (k : ℕ) (bit : Bool) :
    (doubleIndexTrace (oneHotIndex k) bit).2 ≤ 2 * k + 1 := by
  induction k with
  | zero => cases bit <;> decide
  | succ k ih =>
      have hk : oneHotIndex (k + 1) = false :: oneHotIndex k := by
        simp [oneHotIndex, List.replicate_succ]
      rw [hk, doubleIndexTrace]
      omega



theorem bitsToIndexTrace_value (bits : List Bool) :
    (bitsToIndexTrace bits).1 = oneHotIndex (value bits) := by
  induction bits with
  | nil => rfl
  | cons bit bs ih =>
      simp only [bitsToIndexTrace, ih, doubleIndexTrace_value, value]
      congr 1
      omega

theorem bitsToIndexTrace_cost_le (bits : List Bool) :
    (bitsToIndexTrace bits).2 ≤ 4 * (bits.length + 1) * (value bits + 1) := by
  induction bits with
  | nil => simp [bitsToIndexTrace, value]
  | cons bit bs ih =>
      have hd := doubleIndexTrace_cost_le (value bs) bit
      rw [← bitsToIndexTrace_value bs] at hd
      simp only [bitsToIndexTrace, value, List.length_cons]
      cases bit <;> simp [bitValue] at * <;> nlinarith






end FbddLow.BinaryStorage






@[expose] public section

namespace FbddLow.BinaryOps









theorem fullAdder_correct (a b carry : Bool) :
    bitValue a + bitValue b + bitValue carry =
      bitValue (sumBit a b carry) + 2 * bitValue (carryBit a b carry) := by
  cases a <;> cases b <;> cases carry <;> decide

theorem value_head_tail (xs : List Bool) :
    value xs = bitValue (xs.headD false) + 2 * value xs.tail := by
  cases xs with
  | nil => simp [value, bitValue]
  | cons a as => rfl

theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [Nat.zero_bits, value]
  | bit b n h ih =>
      rw [Nat.bits_append_bit n b h]
      cases b <;> simp [value, ih, bitValue, Nat.bit, Nat.add_comm]

theorem value_lt_two_pow_length (xs : List Bool) :
    value xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [value]
  | cons a as ih =>
      cases a <;> simp [value, bitValue, pow_succ] <;> omega



theorem addTrace_value (n : ℕ) (xs ys : List Bool) (carry : Bool)
    (hx : xs.length ≤ n) (hy : ys.length ≤ n) :
    value (addTrace n xs ys carry).1 = value xs + value ys + bitValue carry := by
  induction n generalizing xs ys carry with
  | zero =>
      have ex : xs = [] := by
        cases xs with
        | nil => rfl
        | cons a as => simp at hx
      have ey : ys = [] := by
        cases ys with
        | nil => rfl
        | cons b bs => simp at hy
      subst xs
      subst ys
      cases carry <;> simp [addTrace, value, bitValue]
  | succ n ih =>
      have hx' : xs.tail.length ≤ n := by
        cases xs with
        | nil => simp
        | cons a as => simpa using Nat.le_of_succ_le_succ hx
      have hy' : ys.tail.length ≤ n := by
        cases ys with
        | nil => simp
        | cons b bs => simpa using Nat.le_of_succ_le_succ hy
      have hr := ih xs.tail ys.tail (carryBit (xs.headD false) (ys.headD false) carry) hx' hy'
      have ha := fullAdder_correct (xs.headD false) (ys.headD false) carry
      have hxs := value_head_tail xs
      have hys := value_head_tail ys
      simp only [addTrace, value]
      omega

theorem addTrace_cost (n : ℕ) (xs ys : List Bool) (carry : Bool) :
    (addTrace n xs ys carry).2 = 1 + 8 * n := by
  induction n generalizing xs ys carry with
  | zero => rfl
  | succ n ih =>
      simp only [addTrace, ih]
      omega

theorem addTrace_length (n : ℕ) (xs ys : List Bool) (carry : Bool) :
    (addTrace n xs ys carry).1.length ≤ n + 1 := by
  induction n generalizing xs ys carry with
  | zero => cases carry <;> simp [addTrace]
  | succ n ih =>
      simp only [addTrace, List.length_cons]
      have h := ih xs.tail ys.tail (carryBit (xs.headD false) (ys.headD false) carry)
      omega











theorem compareTrace_correct (n : ℕ) (xs ys : List Bool)
    (hx : xs.length ≤ n) (hy : ys.length ≤ n) :
    ((compareTrace n xs ys).lt = true ↔ value xs < value ys) ∧
    ((compareTrace n xs ys).eq = true ↔ value xs = value ys) := by
  induction n generalizing xs ys with
  | zero =>
      have ex : xs = [] := by
        cases xs with
        | nil => rfl
        | cons a as => simp at hx
      have ey : ys = [] := by
        cases ys with
        | nil => rfl
        | cons b bs => simp at hy
      subst xs
      subst ys
      simp [compareTrace, value]
  | succ n ih =>
      have hx' : xs.tail.length ≤ n := by
        cases xs with
        | nil => simp
        | cons a as => simpa using Nat.le_of_succ_le_succ hx
      have hy' : ys.tail.length ≤ n := by
        cases ys with
        | nil => simp
        | cons b bs => simpa using Nat.le_of_succ_le_succ hy
      obtain ⟨hlt, heq⟩ := ih xs.tail ys.tail hx' hy'
      have hxs := value_head_tail xs
      have hys := value_head_tail ys
      cases ha : xs.headD false <;> cases hb : ys.headD false <;>
        simp only [ha, hb] at hxs hys <;>
        simp [bitValue] at hxs hys <;>
        simp only [compareTrace, ha, hb] <;>
        simp [hlt, heq] <;> omega

theorem compareTrace_cost (n : ℕ) (xs ys : List Bool) :
    (compareTrace n xs ys).cost = 1 + 8 * n := by
  induction n generalizing xs ys with
  | zero => rfl
  | succ n ih =>
      simp only [compareTrace, ih]
      omega









theorem fullSubtractor_correct (a b borrow : Bool) :
    bitValue a + 2 * bitValue (borrowBit a b borrow) =
      bitValue b + bitValue borrow + bitValue (sumBit a b borrow) := by
  cases a <;> cases b <;> cases borrow <;> decide





theorem subTrace_value (n : ℕ) (xs ys : List Bool) (borrow : Bool)
    (hx : xs.length ≤ n) (hy : ys.length ≤ n) :
    value (subTrace n xs ys borrow).bits + value ys + bitValue borrow =
      value xs + 2 ^ n * bitValue (subTrace n xs ys borrow).borrow := by
  induction n generalizing xs ys borrow with
  | zero =>
      have ex : xs = [] := by
        cases xs with
        | nil => rfl
        | cons a as => simp at hx
      have ey : ys = [] := by
        cases ys with
        | nil => rfl
        | cons b bs => simp at hy
      subst xs
      subst ys
      simp [subTrace, value]
  | succ n ih =>
      have hx' : xs.tail.length ≤ n := by
        cases xs with
        | nil => simp
        | cons a as => simpa using Nat.le_of_succ_le_succ hx
      have hy' : ys.tail.length ≤ n := by
        cases ys with
        | nil => simp
        | cons b bs => simpa using Nat.le_of_succ_le_succ hy
      have hr := ih xs.tail ys.tail (borrowBit (xs.headD false) (ys.headD false) borrow) hx' hy'
      have ha := fullSubtractor_correct (xs.headD false) (ys.headD false) borrow
      have hxs := value_head_tail xs
      have hys := value_head_tail ys
      simp only [subTrace, value, pow_succ]
      have hcomm (x y : ℕ) : (x * 2) * y = 2 * (x * y) := by ac_rfl
      rw [hcomm]
      omega

theorem subTrace_cost (n : ℕ) (xs ys : List Bool) (borrow : Bool) :
    (subTrace n xs ys borrow).cost = 1 + 8 * n := by
  induction n generalizing xs ys borrow with
  | zero => rfl
  | succ n ih =>
      simp only [subTrace, ih]
      omega

theorem subTrace_length (n : ℕ) (xs ys : List Bool) (borrow : Bool) :
    (subTrace n xs ys borrow).bits.length = n := by
  induction n generalizing xs ys borrow with
  | zero => rfl
  | succ n ih => simp [subTrace, ih]

/-- If the unsigned inputs fit the width and the minuend is at least the
subtrahend, the output is the exact natural subtraction with no final borrow. -/
theorem subTrace_correct {n : ℕ} (xs ys : List Bool)
    (hx : xs.length ≤ n) (hy : ys.length ≤ n) (h : value ys ≤ value xs) :
    value (subTrace n xs ys false).bits = value xs - value ys ∧
      (subTrace n xs ys false).borrow = false := by
  let q := subTrace n xs ys false
  have hv := subTrace_value n xs ys false hx hy
  have hq : value q.bits < 2 ^ n := by
    have hlen := value_lt_two_pow_length q.bits
    simpa [q, subTrace_length] using hlen
  change value q.bits + value ys + bitValue false =
    value xs + 2 ^ n * bitValue q.borrow at hv
  simp only [bitValue, Bool.false_eq_true, if_false, Nat.add_zero] at hv
  change value q.bits = value xs - value ys ∧ q.borrow = false
  cases hb : q.borrow <;> simp [hb] at hv ⊢ <;> omega









theorem reduceBitsTrace_value (p x : List Bool) :
    value (reduceBitsTrace p x).1 = reduceOnce (value p) (value x) := by
  let n := max x.length p.length
  have hc := (compareTrace_correct n x p (Nat.le_max_left _ _) (Nat.le_max_right _ _)).1
  by_cases h : value x < value p
  · have hb : (compareTrace n x p).lt = true := hc.mpr h
    simp [reduceBitsTrace, n, hb, reduceOnce, h]
  · have hb : (compareTrace n x p).lt = false := by
      cases he : (compareTrace n x p).lt with
      | false => rfl
      | true => exact False.elim (h (hc.mp he))
    have hsub := (subTrace_correct x p (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      (Nat.le_of_not_gt h)).1
    simp [reduceBitsTrace, n, hb, reduceOnce, h, hsub]

theorem reduceBitsTrace_cost_le (p x : List Bool) :
    (reduceBitsTrace p x).2 ≤
      p.length + x.length + 3 + 16 * max x.length p.length := by
  dsimp only [reduceBitsTrace]
  split <;> simp [compareTrace_cost, subTrace_cost] <;> omega

theorem reduceBitsTrace_length_le (p x : List Bool) :
    (reduceBitsTrace p x).1.length ≤ max x.length p.length := by
  dsimp only [reduceBitsTrace]
  split
  · exact Nat.le_max_left _ _
  · simp [subTrace_length]



theorem addResidueBitsTrace_value (p a b : List Bool) :
    value (addResidueBitsTrace p a b).1 =
      addResidue (value p) (value a) (value b) := by
  have hsum := addTrace_value (max a.length b.length) a b false
    (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  simp only [addResidueBitsTrace, addResidue, reduceBitsTrace_value]
  simpa [bitValue] using congrArg (reduceOnce (value p)) hsum

theorem addResidueBitsTrace_cost_le (p a b : List Bool) :
    (addResidueBitsTrace p a b).2 ≤
      a.length + b.length + p.length + max a.length b.length + 1 +
        5 + 8 * max a.length b.length +
        16 * max (max a.length b.length + 1) p.length := by
  let n := max a.length b.length
  let r := addTrace n a b false
  have hlen : r.1.length ≤ n + 1 := addTrace_length n a b false
  have hcost : r.2 = 1 + 8 * n := addTrace_cost n a b false
  have hred := reduceBitsTrace_cost_le p r.1
  have hscan : p.length + r.1.length ≤ p.length + n + 1 := by omega
  have hmax : max r.1.length p.length ≤ max (n + 1) p.length := by
    apply max_le
    · exact le_trans hlen (le_max_left _ _)
    · exact le_max_right _ _
  change r.2 + (reduceBitsTrace p r.1).2 + 1 ≤ _
  omega

theorem addResidueBitsTrace_length_le (p a b : List Bool) :
    (addResidueBitsTrace p a b).1.length ≤
      max (max a.length b.length + 1) p.length := by
  let n := max a.length b.length
  let r := addTrace n a b false
  have hlen : r.1.length ≤ n + 1 := addTrace_length n a b false
  have hmax : max r.1.length p.length ≤ max (n + 1) p.length := by
    apply max_le
    · exact le_trans hlen (le_max_left _ _)
    · exact le_max_right _ _
  change (reduceBitsTrace p r.1).1.length ≤ _
  exact le_trans (reduceBitsTrace_length_le p r.1) hmax



theorem subResidueBitsTrace_value (p a b : List Bool)
    (h : value b ≤ value a + value p) :
    value (subResidueBitsTrace p a b).1 =
      subResidue (value p) (value a) (value b) := by
  let n := max a.length p.length
  let sum := addTrace n a p false
  let m := max sum.1.length b.length
  have hsum : value sum.1 = value a + value p := by
    have ha := addTrace_value n a p false (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    simpa [sum, bitValue] using ha
  have hdifference := (subTrace_correct sum.1 b (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) (by omega)).1
  change value (reduceBitsTrace p (subTrace m sum.1 b false).bits).1 = _
  rw [reduceBitsTrace_value, hdifference, hsum]
  rfl

theorem subResidueBitsTrace_cost_le (p a b : List Bool) :
    (subResidueBitsTrace p a b).2 ≤
      a.length + p.length + max a.length p.length + 1 + b.length +
        max (max a.length p.length + 1) b.length + p.length +
        7 + 8 * max a.length p.length +
        8 * max (max a.length p.length + 1) b.length +
        16 * max (max (max a.length p.length + 1) b.length) p.length := by
  let n := max a.length p.length
  let sum := addTrace n a p false
  let m := max sum.1.length b.length
  let q := subTrace m sum.1 b false
  let bound := max (n + 1) b.length
  have hsumlen : sum.1.length ≤ n + 1 := addTrace_length n a p false
  have hsumcost : sum.2 = 1 + 8 * n := addTrace_cost n a p false
  have hm : m ≤ bound := by
    apply max_le
    · exact le_trans hsumlen (le_max_left _ _)
    · exact le_max_right _ _
  have hqcost : q.cost = 1 + 8 * m := subTrace_cost m sum.1 b false
  have hqlen : q.bits.length = m := subTrace_length m sum.1 b false
  have hred := reduceBitsTrace_cost_le p q.bits
  have hscan : a.length + p.length + n + 1 + b.length + m + p.length ≤
      a.length + p.length + n + 1 + b.length + bound + p.length := by omega
  have hmax : max q.bits.length p.length ≤ max bound p.length := by
    rw [hqlen]
    apply max_le
    · exact le_trans hm (le_max_left _ _)
    · exact le_max_right _ _
  change sum.2 + q.cost + (reduceBitsTrace p q.bits).2 + 1 ≤ _
  omega

theorem subResidueBitsTrace_length_le (p a b : List Bool) :
    (subResidueBitsTrace p a b).1.length ≤
      max (max (max a.length p.length + 1) b.length) p.length := by
  let n := max a.length p.length
  let sum := addTrace n a p false
  let m := max sum.1.length b.length
  let q := subTrace m sum.1 b false
  let bound := max (n + 1) b.length
  have hsumlen : sum.1.length ≤ n + 1 := addTrace_length n a p false
  have hm : m ≤ bound := by
    apply max_le
    · exact le_trans hsumlen (le_max_left _ _)
    · exact le_max_right _ _
  have hqlen : q.bits.length = m := subTrace_length m sum.1 b false
  have hmax : max q.bits.length p.length ≤ max bound p.length := by
    rw [hqlen]
    apply max_le
    · exact le_trans hm (le_max_left _ _)
    · exact le_max_right _ _
  change (reduceBitsTrace p q.bits).1.length ≤ _
  exact le_trans (reduceBitsTrace_length_le p q.bits) hmax



theorem powTwoBitsTrace_value (p : List Bool) (i : ℕ) :
    value (powTwoBitsTrace p i).1 = powTwoResidue (value p) i := by
  induction i with
  | zero => simp [powTwoBitsTrace, powTwoResidue, reduceBitsTrace_value, value, bitValue]
  | succ i ih => simp [powTwoBitsTrace, powTwoResidue, addResidueBitsTrace_value, ih]

theorem powTwoBitsTrace_length_le (p : List Bool) (i : ℕ) :
    (powTwoBitsTrace p i).1.length ≤ p.length + i + 1 := by
  induction i with
  | zero =>
      have h := reduceBitsTrace_length_le p [true]
      simp only [powTwoBitsTrace, List.length_cons, List.length_nil] at h ⊢
      have hm : max 1 p.length ≤ p.length + 1 := by omega
      exact le_trans h hm
  | succ i ih =>
      have h := addResidueBitsTrace_length_le p
        (powTwoBitsTrace p i).1 (powTwoBitsTrace p i).1
      simp only [powTwoBitsTrace]
      have hm : max
          (max (powTwoBitsTrace p i).1.length (powTwoBitsTrace p i).1.length + 1)
          p.length ≤ p.length + (i + 1) + 1 := by
        simp only [max_self]
        apply max_le <;> omega
      exact le_trans h hm

theorem powTwoBitsTrace_cost_le (p : List Bool) (i : ℕ) :
    (powTwoBitsTrace p i).2 ≤ (i + 1) * (40 * (p.length + i) + 50) := by
  induction i with
  | zero =>
      have h := reduceBitsTrace_cost_le p [true]
      simp only [powTwoBitsTrace, List.length_cons, List.length_nil, Nat.add_zero,
        Nat.zero_add, Nat.one_mul] at h ⊢
      have hm : max 1 p.length ≤ p.length + 1 := by omega
      omega
  | succ i ih =>
      have hlen := powTwoBitsTrace_length_le p i
      have h := addResidueBitsTrace_cost_le p
        (powTwoBitsTrace p i).1 (powTwoBitsTrace p i).1
      have hm : max
          (max (powTwoBitsTrace p i).1.length (powTwoBitsTrace p i).1.length + 1)
          p.length ≤ p.length + i + 2 := by
        simp only [max_self]
        apply max_le <;> omega
      simp only [max_self] at h hm
      simp only [powTwoBitsTrace]
      nlinarith



theorem shiftBitsTrace_value (p r : List Bool) (i : ℕ)
    (hp : 0 < value p) :
    value (shiftBitsTrace p r i).1 =
      subResidue (value p) (value r) (powTwoResidue (value p) i) := by
  have hpow : value (powTwoBitsTrace p i).1 < value p := by
    rw [powTwoBitsTrace_value]
    exact powTwoResidue_lt hp
  have hsub := subResidueBitsTrace_value p r (powTwoBitsTrace p i).1 (by omega)
  simpa [shiftBitsTrace, powTwoBitsTrace_value] using hsub

theorem shiftBitsTrace_cost_le (p r : List Bool) (i : ℕ) :
    (shiftBitsTrace p r i).2 ≤
      (i + 1) * (40 * (p.length + i) + 50) +
        48 * (p.length + r.length + i + 4) + 8 := by
  let power := powTwoBitsTrace p i
  let bound := p.length + r.length + i + 4
  have hp := powTwoBitsTrace_cost_le p i
  have hlen := powTwoBitsTrace_length_le p i
  have hsub := subResidueBitsTrace_cost_le p r power.1
  have h1 : max r.length p.length ≤ bound := by
    dsimp [bound]
    apply max_le <;> omega
  have h2 : max (max r.length p.length + 1) power.1.length ≤ bound := by
    apply max_le
    · dsimp [bound] at *
      omega
    · dsimp [power, bound] at *
      omega
  have h3 : max (max (max r.length p.length + 1) power.1.length) p.length ≤ bound := by
    apply max_le
    · exact h2
    · dsimp [bound]
      omega
  change power.2 + (subResidueBitsTrace p r power.1).2 + 1 ≤ _
  dsimp only [power, bound] at *
  omega

theorem shiftBitsTrace_length_le (p r : List Bool) (i : ℕ) :
    (shiftBitsTrace p r i).1.length ≤ p.length + r.length + i + 4 := by
  let power := powTwoBitsTrace p i
  let bound := p.length + r.length + i + 4
  have hlen := powTwoBitsTrace_length_le p i
  have hsub := subResidueBitsTrace_length_le p r power.1
  have h1 : max r.length p.length ≤ bound := by
    dsimp [bound]
    apply max_le <;> omega
  have h2 : max (max r.length p.length + 1) power.1.length ≤ bound := by
    apply max_le
    · dsimp [bound] at *
      omega
    · dsimp [power, bound] at *
      omega
  have h3 : max (max (max r.length p.length + 1) power.1.length) p.length ≤ bound := by
    apply max_le
    · exact h2
    · dsimp [bound]
      omega
  change (subResidueBitsTrace p r power.1).1.length ≤ _
  dsimp only [power, bound] at *
  omega





































end FbddLow.BinaryOps




@[expose] public section

namespace FbddLow.BinaryStorage



theorem readAt_getElem {α : Type} [Inhabited α] (xs : List α) (i : ℕ) :
    readAt xs i = (xs[i]?).getD default := by
  induction xs generalizing i with
  | nil => cases i <;> simp [readAt]
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i => simpa [readAt] using ih i

theorem readAt_map {α β : Type} [Inhabited α] [Inhabited β]
    (f : α → β) (hdefault : f default = default) (xs : List α) (i : ℕ) :
    readAt (xs.map f) i = f (readAt xs i) := by
  induction xs generalizing i with
  | nil => cases i <;> simp [readAt, hdefault]
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i => simpa [readAt] using ih i



theorem readTrace_oneHot {α : Type} [Inhabited α] (xs : List α) (i : ℕ)
    (suffix : List Bool) :
    (readTrace xs (List.replicate i false ++ true :: suffix)).1 = readAt xs i := by
  induction i generalizing xs with
  | zero => cases xs <;> simp [readTrace, readAt]
  | succ i ih =>
      cases xs with
      | nil => simp [readTrace, readAt]
      | cons x xs => simpa [readTrace, readAt, List.replicate_succ] using ih xs

/-- The list implementation reads the same entry as the original array
lookup when the list is the array's representation. -/
theorem readTrace_array {α : Type} [Inhabited α] (xs : Array α) (i : ℕ)
    (suffix : List Bool) :
    (readTrace xs.toList (List.replicate i false ++ true :: suffix)).1 =
      xs.getD i default := by
  rw [readTrace_oneHot, readAt_getElem]
  simp [Array.getD_eq_getD_getElem?]

theorem readTrace_cost_le {α : Type} [Inhabited α] (xs : List α) (index : List Bool) :
    (readTrace xs index).2 ≤ 2 * (index.length + 1) := by
  induction index generalizing xs with
  | nil => cases xs <;> simp [readTrace]
  | cons b bs ih =>
      cases xs with
      | nil => simp [readTrace] <;> omega
      | cons x xs =>
          have h := ih xs
          cases b <;> simp [readTrace] <;> omega





theorem writeTrace_oneHot (xs : List Bool) (i : ℕ) (suffix : List Bool) (v : Bool) :
    (writeTrace xs (List.replicate i false ++ true :: suffix) v).1 = writeAt xs i v := by
  induction i generalizing xs with
  | zero => cases xs <;> simp [writeTrace, writeAt]
  | succ i ih =>
      cases xs with
      | nil => simp [writeTrace, writeAt]
      | cons x xs => simpa [writeTrace, writeAt, List.replicate_succ] using ih xs

theorem writeTrace_cost_le (xs index : List Bool) (v : Bool) :
    (writeTrace xs index v).2 ≤ 2 * (index.length + 1) := by
  induction index generalizing xs with
  | nil => cases xs <;> simp [writeTrace]
  | cons b bs ih =>
      cases xs with
      | nil => simp [writeTrace] <;> omega
      | cons x xs =>
          have h := ih xs
          cases b <;> simp [writeTrace] <;> omega

theorem writeTrace_length (xs index : List Bool) (v : Bool) :
    (writeTrace xs index v).1.length = xs.length := by
  induction index generalizing xs with
  | nil => cases xs <;> simp [writeTrace]
  | cons b bs ih =>
      cases xs with
      | nil => simp [writeTrace]
      | cons x xs => cases b <;> simp [writeTrace, ih]










end FbddLow.BinaryStorage




@[expose] public section

namespace FbddLow












theorem decodeFinBits_encodeFinBits {N : ℕ} (i : Fin N) :
    decodeFinBits (encodeFinBits i) = some i := by
  have hfilter :
      Finset.univ.filter (fun j : Fin N =>
        (encodeFinBits i).getD j.val false) = {i} := by
    ext j
    simp [encodeFinBits, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  unfold decodeFinBits
  rw [hfilter]
  simp [encodeFinBits]

theorem encodeFinBits_size {N : ℕ} (i : Fin N) :
    (encodeFinBits i).size = N := by
  simp [encodeFinBits]













theorem decodeNodeBits_encodeNodeBits {n s : ℕ} (op : SparseBDD.Op n s) :
    decodeNodeBits (encodeNodeBits op) = some op := by
  cases op with
  | out b => simp [encodeNodeBits, decodeNodeBits]
  | test i l r =>
      simp [encodeNodeBits, decodeNodeBits, decodeFinBits_encodeFinBits,
        encodeFinBits_size]




theorem encodeNodeBits_widths {n s : ℕ} (op : SparseBDD.Op n s) :
    (encodeNodeBits op).varBits.size = n ∧
      (encodeNodeBits op).low.size = s ∧
      (encodeNodeBits op).high.size = s := by
  cases op <;> simp [encodeNodeBits, encodeFinBits_size, Array.size_replicate]











theorem decodeFinsetBits_encodeFinsetBits {n : ℕ} (A : Finset (Fin n)) :
    decodeFinsetBits (encodeFinsetBits A) = A := by
  ext i
  simp [decodeFinsetBits, encodeFinsetBits, Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn]

















theorem decodeNodeList_success_length {n s : ℕ}
    (xs : List (NodeBits n s)) (ops : List (SparseBDD.Op n s))
    (h : decodeNodeList xs = some ops) : ops.length = xs.length := by
  induction xs generalizing ops with
  | nil => simp [decodeNodeList] at h; simp [h]
  | cons b bs ih =>
      cases hd : decodeNodeBits b with
      | none => simp [decodeNodeList, hd] at h
      | some op =>
          cases ht : decodeNodeList bs with
          | none => simp [decodeNodeList, hd, ht] at h
          | some tail =>
              have heq : op :: tail = ops := by
                simpa [decodeNodeList, hd, ht] using h
              rw [← heq]
              simp [ih tail ht]







theorem decodeNodeList_encodeNodeList {n s : ℕ}
    (xs : List (SparseBDD.Op n s)) :
    decodeNodeList (xs.map encodeNodeBits) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [decodeNodeList, decodeNodeBits_encodeNodeBits, ih]

theorem decodeNodeArray_encodeNodeArray {n s : ℕ}
    (xs : Array (SparseBDD.Op n s)) :
    decodeNodeArray (xs.map encodeNodeBits) = some xs := by
  simp [decodeNodeArray, Array.toList_map, decodeNodeList_encodeNodeList]



















































theorem liveVectorWidthListTrace_cost_eq {n : ℕ} (xs : List BitWord) :
    (liveVectorWidthListTrace (n := n) xs).2 = xs.length + 1 := by
  induction xs with
  | nil => simp [liveVectorWidthListTrace]
  | cons bits xs ih =>
      simp [liveVectorWidthListTrace, ih]
      omega





theorem liveVectorsWidthOkTrace_cost_le {n : ℕ} (xs : Array BitWord) :
    (liveVectorsWidthOkTrace (n := n) xs).2 ≤ 2 * xs.size + 1 := by
  simp only [liveVectorsWidthOkTrace, Prod.snd,
    liveVectorWidthListTrace_cost_eq]
  have hlen : xs.toList.length = xs.size := by simp
  omega















theorem liveVectorsWidthOk_encode {n s : ℕ}
    (E : ArrayEncodedDag n s) :
    liveVectorsWidthOk (n := n) (E.liveData.map encodeFinsetBits) = true := by
  simp [liveVectorsWidthOk, Array.toList_map, encodeFinsetBits_size]



theorem decodeDagBits_encodeDagBits {n s : ℕ}
    (E : ArrayEncodedDag n s) :
    decodeDagBits (encodeDagBits E) = some E := by
    have hvalid : decodedArraysValidB E.opData E.liveData = true :=
      (decodedArraysValidB_iff E.opData E.liveData).2 E.valid
    simp [decodeDagBits, encodeDagBits, decodeFinBits_encodeFinBits,
      decodeNodeArray_encodeNodeArray, Array.map_map, Function.comp_def,
      decodeFinsetBits_encodeFinsetBits, Array.size_map, E.opSize, E.liveSize,
      hvalid, liveVectorsWidthOk_encode, encodeFinBits_size]





























theorem flattenNodeRecord_length {n s : ℕ} (b : NodeBits n s) :
    (flattenNodeRecord b).length =
      2 + b.varBits.size + b.low.size + b.high.size := by
  simp [flattenNodeRecord, Nat.add_assoc]
  omega

theorem take_append_left {α : Type} (xs ys : List α) :
    (xs ++ ys).take xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem drop_append_left {α : Type} (xs ys : List α) :
    (xs ++ ys).drop xs.length = ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem unflattenNodeRecord_flattenNodeRecord {n s : ℕ} (b : NodeBits n s)
    (hv : b.varBits.size = n) (hl : b.low.size = s) (hh : b.high.size = s) :
    unflattenNodeRecord (flattenNodeRecord b) = some b := by
  have hvar :
      (b.varBits.toList ++ (b.low.toList ++ b.high.toList)).take n =
        b.varBits.toList := by
    simpa [hv] using
      (take_append_left b.varBits.toList (b.low.toList ++ b.high.toList))
  have hdrop :
      (b.varBits.toList ++ (b.low.toList ++ b.high.toList)).drop n =
        b.low.toList ++ b.high.toList := by
    simpa [hv] using
      (drop_append_left b.varBits.toList (b.low.toList ++ b.high.toList))
  have hlow :
      ((b.varBits.toList ++ (b.low.toList ++ b.high.toList)).drop n).take s =
        b.low.toList := by
    rw [hdrop]
    simpa [hl] using (take_append_left b.low.toList b.high.toList)
  have hprefix :
      (b.varBits.toList ++ b.low.toList).length = n + s := by
    simp [hv, hl]
  have hhigh :
      (b.varBits.toList ++ (b.low.toList ++ b.high.toList)).drop (n + s) =
        b.high.toList := by
    rw [← List.append_assoc, ← hprefix]
    exact drop_append_left (b.varBits.toList ++ b.low.toList) b.high.toList
  simp [unflattenNodeRecord, flattenNodeRecord, hv, hl, hh, hvar, hlow, hhigh,
    Array.toArray_toList]
  omega










theorem unflattenNodeBitsList_flattenNodeBitsList {n s : ℕ}
    (xs : List (NodeBits n s))
    (hwidth : ∀ b ∈ xs,
      b.varBits.size = n ∧ b.low.size = s ∧ b.high.size = s) :
    unflattenNodeBitsList (n := n) (s := s) xs.length
      (flattenNodeBitsList xs) = some xs := by
  induction xs with
  | nil => simp [unflattenNodeBitsList, flattenNodeBitsList]
  | cons b xs ih =>
      have hb := hwidth b (by simp)
      have htail : ∀ c ∈ xs,
          c.varBits.size = n ∧ c.low.size = s ∧ c.high.size = s := by
        intro c hc
        exact hwidth c (by simp [hc])
      have hlen : (flattenNodeRecord b).length = 2 + n + s + s := by
        simp [flattenNodeRecord_length, hb]
      have htake :
          (flattenNodeRecord b ++ flattenNodeBitsList xs).take
              (2 + n + s + s) = flattenNodeRecord b := by
        rw [← hlen]
        exact take_append_left _ _
      have hdrop :
          (flattenNodeRecord b ++ flattenNodeBitsList xs).drop
              (2 + n + s + s) = flattenNodeBitsList xs := by
        rw [← hlen]
        exact drop_append_left _ _
      simp [unflattenNodeBitsList, flattenNodeBitsList, htake, hdrop,
        unflattenNodeRecord_flattenNodeRecord, hb, ih htail]



theorem unflattenWordList_flattenWordList {n : ℕ}
    (xs : List BitWord) (hwidth : ∀ b ∈ xs, b.size = n) :
    unflattenWordList n xs.length (flattenWordList xs) = some xs := by
  induction xs with
  | nil => simp [unflattenWordList, flattenWordList]
  | cons b xs ih =>
      have hb := hwidth b (by simp)
      have htail : ∀ c ∈ xs, c.size = n := by
        intro c hc
        exact hwidth c (by simp [hc])
      have htake : (b.toList ++ flattenWordList xs).take n = b.toList := by
        simpa [hb] using (take_append_left b.toList (flattenWordList xs))
      have hdrop : (b.toList ++ flattenWordList xs).drop n = flattenWordList xs := by
        simpa [hb] using (drop_append_left b.toList (flattenWordList xs))
      simp [unflattenWordList, flattenWordList, hb, htake, hdrop, ih htail]
theorem flattenNodeBitsList_length {n s : ℕ}
    (xs : List (NodeBits n s))
    (hwidth : ∀ b ∈ xs,
      b.varBits.size = n ∧ b.low.size = s ∧ b.high.size = s) :
    (flattenNodeBitsList xs).length = xs.length * (2 + n + s + s) := by
  induction xs with
  | nil => simp [flattenNodeBitsList]
  | cons b xs ih =>
      have hb := hwidth b (by simp)
      have htail : ∀ c ∈ xs,
          c.varBits.size = n ∧ c.low.size = s ∧ c.high.size = s := by
        intro c hc
        exact hwidth c (by simp [hc])
      simp [flattenNodeBitsList, flattenNodeRecord_length, hb, ih htail]
      ring

theorem flattenWordList_length {n : ℕ} (xs : List BitWord)
    (hwidth : ∀ b ∈ xs, b.size = n) :
    (flattenWordList xs).length = xs.length * n := by
  induction xs with
  | nil => simp [flattenWordList]
  | cons b xs ih =>
      have hb := hwidth b (by simp)
      have htail : ∀ c ∈ xs, c.size = n := by
        intro c hc
        exact hwidth c (by simp [hc])
      simp [flattenWordList, hb, ih htail]
      ring



theorem flattenDagBits_length {n s : ℕ} (bits : EncodedDagBits n s)
    (hroot : bits.rootBits.size = s) (hops : bits.opBits.size = s)
    (hnode : ∀ b ∈ bits.opBits.toList,
      b.varBits.size = n ∧ b.low.size = s ∧ b.high.size = s)
    (hlive : bits.liveBits.size = s)
    (hword : ∀ b ∈ bits.liveBits.toList, b.size = n) :
    (flattenDagBits bits).length = s + s * (2 + n + s + s) + s * n := by
  have hnodes : (flattenNodeBitsList bits.opBits.toList).length =
      s * (2 + n + s + s) := by
    have hcount : bits.opBits.toList.length = s := by simpa using hops
    simpa [hcount] using flattenNodeBitsList_length bits.opBits.toList hnode
  have hwords : (flattenWordList bits.liveBits.toList).length = s * n := by
    have hcount : bits.liveBits.toList.length = s := by simpa using hlive
    simpa [hcount] using flattenWordList_length bits.liveBits.toList hword
  have hlen :
      bits.rootBits.size +
        ((flattenNodeBitsList bits.opBits.toList).length +
          (flattenWordList bits.liveBits.toList).length) =
        s + s * (2 + n + s + s) + s * n := by
    rw [hroot, hnodes, hwords]
    ring_nf
  calc
    (flattenDagBits bits).length =
        bits.rootBits.size +
          ((flattenNodeBitsList bits.opBits.toList).length +
            (flattenWordList bits.liveBits.toList).length) := by
      simp [flattenDagBits, Nat.add_assoc]
    _ = s + s * (2 + n + s + s) + s * n := hlen

theorem unflattenDagBits_flattenDagBits {n s : ℕ}
    (bits : EncodedDagBits n s)
    (hroot : bits.rootBits.size = s) (hops : bits.opBits.size = s)
    (hnode : ∀ b ∈ bits.opBits.toList,
      b.varBits.size = n ∧ b.low.size = s ∧ b.high.size = s)
    (hlive : bits.liveBits.size = s)
    (hword : ∀ b ∈ bits.liveBits.toList, b.size = n) :
    unflattenDagBits (flattenDagBits bits) = some bits := by
  have hflat := flattenDagBits_length bits hroot hops hnode hlive hword
  have hnodes : (flattenNodeBitsList bits.opBits.toList).length =
      s * (2 + n + s + s) := by
    simpa [hops] using flattenNodeBitsList_length bits.opBits.toList hnode
  have hwords : (flattenWordList bits.liveBits.toList).length = s * n := by
    simpa [hlive] using flattenWordList_length bits.liveBits.toList hword
  have hnodesParsed :
      unflattenNodeBitsList (n := n) (s := s) s
        (flattenNodeBitsList bits.opBits.toList) = some bits.opBits.toList := by
    have hcount : bits.opBits.toList.length = s := by simpa using hops
    simpa [hcount] using
      (unflattenNodeBitsList_flattenNodeBitsList bits.opBits.toList hnode)
  have hliveParsed :
      unflattenWordList n s (flattenWordList bits.liveBits.toList) =
        some bits.liveBits.toList := by
    have hcount : bits.liveBits.toList.length = s := by simpa using hlive
    simpa [hcount] using
      (unflattenWordList_flattenWordList bits.liveBits.toList hword)
  have hrootTake :
      (bits.rootBits.toList ++
        (flattenNodeBitsList bits.opBits.toList ++
          flattenWordList bits.liveBits.toList)).take s =
        bits.rootBits.toList := by
    simpa [hroot] using
      (take_append_left bits.rootBits.toList
        (flattenNodeBitsList bits.opBits.toList ++
          flattenWordList bits.liveBits.toList))
  have hrootDrop :
      (bits.rootBits.toList ++
        (flattenNodeBitsList bits.opBits.toList ++
          flattenWordList bits.liveBits.toList)).drop s =
        flattenNodeBitsList bits.opBits.toList ++
          flattenWordList bits.liveBits.toList := by
    simpa [hroot] using
      (drop_append_left bits.rootBits.toList
        (flattenNodeBitsList bits.opBits.toList ++
          flattenWordList bits.liveBits.toList))
  have hnodeTake :
      (flattenNodeBitsList bits.opBits.toList ++
        flattenWordList bits.liveBits.toList).take
        (s * (2 + n + s + s)) = flattenNodeBitsList bits.opBits.toList := by
    rw [← hnodes]
    exact take_append_left _ _
  have hnodeDrop :
      (flattenNodeBitsList bits.opBits.toList ++
        flattenWordList bits.liveBits.toList).drop
        (s * (2 + n + s + s)) = flattenWordList bits.liveBits.toList := by
    rw [← hnodes]
    exact drop_append_left _ _
  have hlength :
      s + ((flattenNodeBitsList bits.opBits.toList).length +
        (flattenWordList bits.liveBits.toList).length) =
        s + s * (2 + n + s + s) + s * n := by
    rw [hnodes, hwords]
    ring_nf
  unfold unflattenDagBits
  rw [if_pos hflat]
  simp [flattenDagBits, List.append_assoc, hrootTake, hrootDrop,
    hnodeTake, hnodeDrop, hnodesParsed, hliveParsed, Array.toArray_toList]

theorem encodeDagBits_rootSize {n s : ℕ} (E : ArrayEncodedDag n s) :
    (encodeDagBits E).rootBits.size = s := by
  simp [encodeDagBits, encodeFinBits_size]

theorem encodeDagBits_opSize {n s : ℕ} (E : ArrayEncodedDag n s) :
    (encodeDagBits E).opBits.size = s := by
  simp [encodeDagBits, E.opSize]

theorem encodeDagBits_liveSize {n s : ℕ} (E : ArrayEncodedDag n s) :
    (encodeDagBits E).liveBits.size = s := by
  simp [encodeDagBits, E.liveSize]

theorem encodeDagBits_nodeWidths {n s : ℕ} (E : ArrayEncodedDag n s) :
    ∀ b ∈ (encodeDagBits E).opBits.toList,
      b.varBits.size = n ∧ b.low.size = s ∧ b.high.size = s := by
  intro b hb
  have hm : b ∈ E.opData.toList.map encodeNodeBits := by
    simpa [encodeDagBits, Array.toList_map] using hb
  rcases List.mem_map.mp hm with ⟨op, _hop, rfl⟩
  exact encodeNodeBits_widths op

theorem encodeDagBits_liveWidths {n s : ℕ} (E : ArrayEncodedDag n s) :
    ∀ b ∈ (encodeDagBits E).liveBits.toList, b.size = n := by
  intro b hb
  have hm : b ∈ E.liveData.toList.map encodeFinsetBits := by
    simpa [encodeDagBits, Array.toList_map] using hb
  rcases List.mem_map.mp hm with ⟨A, _hA, rfl⟩
  exact encodeFinsetBits_size A

theorem unflattenEncodeDagBits {n s : ℕ} (E : ArrayEncodedDag n s) :
    unflattenDagBits (flattenDagBits (encodeDagBits E)) =
      some (encodeDagBits E) :=
  unflattenDagBits_flattenDagBits (encodeDagBits E)
    (encodeDagBits_rootSize E) (encodeDagBits_opSize E)
    (encodeDagBits_nodeWidths E) (encodeDagBits_liveSize E)
    (encodeDagBits_liveWidths E)



theorem decodeFlatDagBits_encode {n s : ℕ} (E : ArrayEncodedDag n s) :
    decodeFlatDagBits (flattenDagBits (encodeDagBits E)) = some E := by
  simp [decodeFlatDagBits, unflattenEncodeDagBits, decodeDagBits_encodeDagBits]
theorem flatEncodedDagBits_length {n s : ℕ} (E : ArrayEncodedDag n s) :
    (flattenDagBits (encodeDagBits E)).length = s * (2 * n + 2 * s + 3) := by
  calc
    (flattenDagBits (encodeDagBits E)).length =
        s + s * (2 + n + s + s) + s * n :=
      flattenDagBits_length (encodeDagBits E)
        (encodeDagBits_rootSize E) (encodeDagBits_opSize E)
        (encodeDagBits_nodeWidths E) (encodeDagBits_liveSize E)
        (encodeDagBits_liveWidths E)
    _ = s * (2 * n + 2 * s + 3) := by ring








theorem wireTakeTrace_fst {α : Type} (xs : List α) (n : ℕ) :
    (wireTakeTrace xs n).1 = xs.take n := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
      cases n with
      | zero => rfl
      | succ n => simp [wireTakeTrace, List.take, ih]

theorem wireDropTrace_fst {α : Type} (xs : List α) (n : ℕ) :
    (wireDropTrace xs n).1 = xs.drop n := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
      cases n with
      | zero => rfl
      | succ n => simp [wireDropTrace, List.drop, ih]

theorem wireTakeTrace_cost_le {α : Type} (xs : List α) (n : ℕ) :
    (wireTakeTrace xs n).2 ≤ xs.length + 1 := by
  induction xs generalizing n with
  | nil => cases n <;> simp [wireTakeTrace]
  | cons x xs ih =>
      cases n with
      | zero => simp [wireTakeTrace]
      | succ n =>
          simp only [wireTakeTrace]
          have h := ih n
          have hlen : (x :: xs).length = xs.length + 1 := by simp
          omega

theorem wireDropTrace_cost_le {α : Type} (xs : List α) (n : ℕ) :
    (wireDropTrace xs n).2 ≤ xs.length + 1 := by
  induction xs generalizing n with
  | nil => cases n <;> simp [wireDropTrace]
  | cons x xs ih =>
      cases n with
      | zero => simp [wireDropTrace]
      | succ n =>
          simp only [wireDropTrace]
          have h := ih n
          have hlen : (x :: xs).length = xs.length + 1 := by simp
          omega



theorem unflattenNodeRecordTrace_fst {n s : ℕ} (bits : List Bool) :
    (unflattenNodeRecordTrace (n := n) (s := s) bits).1 =
      unflattenNodeRecord (n := n) (s := s) bits := by
  cases bits with
  | nil => rfl
  | cons tag rest =>
      cases rest with
      | nil => rfl
      | cons value rest =>
          by_cases h : rest.length = n + s + s
          · simp [unflattenNodeRecordTrace, unflattenNodeRecord, h,
              wireTakeTrace_fst, wireDropTrace_fst]
          · simp [unflattenNodeRecordTrace, unflattenNodeRecord, h]




theorem unflattenNodeBitsListTrace_fst {n s : ℕ} (k : ℕ) (bits : List Bool) :
    (unflattenNodeBitsListTrace (n := n) (s := s) k bits).1 =
      unflattenNodeBitsList (n := n) (s := s) k bits := by
  induction k generalizing bits with
  | zero => simp [unflattenNodeBitsListTrace, unflattenNodeBitsList]
  | succ k ih =>
      simp [unflattenNodeBitsListTrace, unflattenNodeBitsList,
        unflattenNodeRecordTrace_fst, wireTakeTrace_fst, wireDropTrace_fst, ih]



theorem wireTakeTrace_length_le {α : Type} (xs : List α) (n : ℕ) :
    (wireTakeTrace xs n).1.length ≤ xs.length := by
  rw [wireTakeTrace_fst]
  simp

theorem wireDropTrace_length_le {α : Type} (xs : List α) (n : ℕ) :
    (wireDropTrace xs n).1.length ≤ xs.length := by
  rw [wireDropTrace_fst]
  simp



theorem unflattenWordListTrace_fst (width k : ℕ) (bits : List Bool) :
    (unflattenWordListTrace width k bits).1 =
      unflattenWordList width k bits := by
  induction k generalizing bits with
  | zero => simp [unflattenWordListTrace, unflattenWordList]
  | succ k ih =>
      simp [unflattenWordListTrace, unflattenWordList,
        wireTakeTrace_fst, wireDropTrace_fst, ih]
theorem unflattenWordListTrace_cost_le (width k : ℕ) (bits : List Bool) :
    (unflattenWordListTrace width k bits).2 ≤
      (k + 1) * (4 * (bits.length + 1)) := by
  induction k generalizing bits with
  | zero =>
      simp [unflattenWordListTrace]
      omega
  | succ k ih =>
      let chunk := wireTakeTrace bits width
      let rest := wireDropTrace bits width
      let tail := unflattenWordListTrace width k rest.1
      have hrestSize : rest.1.length ≤ bits.length := by
        dsimp [rest]
        exact wireDropTrace_length_le bits _
      have htakeCost : chunk.2 ≤ bits.length + 1 := by
        dsimp [chunk]
        exact wireTakeTrace_cost_le bits _
      have hdropCost : rest.2 ≤ bits.length + 1 := by
        dsimp [rest]
        exact wireDropTrace_cost_le bits _
      have hframe : 1 + chunk.2 + rest.2 ≤ 4 * (bits.length + 1) := by
        omega
      have htail := ih rest.1
      have htail' : tail.2 ≤ (k + 1) * (4 * (bits.length + 1)) := by
        dsimp [tail]
        exact le_trans htail
          (Nat.mul_le_mul_left (k + 1)
            (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hrestSize)))
      have hdist :
          (1 + (k + 1)) * (4 * (bits.length + 1)) =
            4 * (bits.length + 1) + (k + 1) * (4 * (bits.length + 1)) := by
        rw [Nat.add_mul]
        simp
      have hsum :
          4 * (bits.length + 1) +
              (k + 1) * (4 * (bits.length + 1)) =
            (k + 2) * (4 * (bits.length + 1)) := by
        rw [show k + 2 = 1 + (k + 1) by omega]
        exact hdist.symm
      change 1 + chunk.2 + rest.2 + tail.2 ≤
        (k + 2) * (4 * (bits.length + 1))
      omega


theorem unflattenNodeRecordTrace_cost_le {n s : ℕ} (bits : List Bool) :
    (unflattenNodeRecordTrace (n := n) (s := s) bits).2 ≤
      8 * (bits.length + 1) := by
  cases bits with
  | nil => simp [unflattenNodeRecordTrace]
  | cons tag rest =>
      cases rest with
      | nil => simp [unflattenNodeRecordTrace]
      | cons value rest =>
          have hrem :
              (wireDropTrace rest n).1.length ≤ rest.length := by
            rw [wireDropTrace_fst]
            simp
          have houter : (tag :: value :: rest).length = rest.length + 2 := by simp
          have hvlen : (wireTakeTrace rest n).1.length ≤ rest.length := by
            rw [wireTakeTrace_fst]
            simp
          have hllen :
              (wireTakeTrace (wireDropTrace rest n).1 s).1.length ≤ rest.length := by
            rw [wireTakeTrace_fst, wireDropTrace_fst]
            simp
          have hrlen : (wireDropTrace rest (n + s)).1.length ≤ rest.length := by
            rw [wireDropTrace_fst]
            simp
          simp only [unflattenNodeRecordTrace, Prod.snd]
          split
          · rename_i h
            have h1 := wireTakeTrace_cost_le rest n
            have h2 := wireDropTrace_cost_le rest n
            have h3 := wireTakeTrace_cost_le (wireDropTrace rest n).1 s
            have h4 := wireDropTrace_cost_le rest (n + s)
            have h3' : (wireTakeTrace (wireDropTrace rest n).1 s).2 ≤ rest.length + 1 :=
              le_trans h3 (by omega)
            omega
          · rename_i h
            omega



theorem unflattenDagBitsTrace_fst {n s : ℕ} (flat : List Bool) :
    (unflattenDagBitsTrace (n := n) (s := s) flat).1 =
      unflattenDagBits (n := n) (s := s) flat := by
  by_cases h : flat.length = s + s * (2 + n + s + s) + s * n
  · simp [unflattenDagBitsTrace, unflattenDagBits, h,
      wireTakeTrace_fst, wireDropTrace_fst,
      unflattenNodeBitsListTrace_fst, unflattenWordListTrace_fst]
  · simp [unflattenDagBitsTrace, unflattenDagBits, h]
theorem unflattenNodeBitsListTrace_cost_le {n s : ℕ} (k : ℕ)
    (bits : List Bool) :
    (unflattenNodeBitsListTrace (n := n) (s := s) k bits).2 ≤
      (k + 1) * (12 * (bits.length + 1)) := by
  induction k generalizing bits with
  | zero =>
      simp [unflattenNodeBitsListTrace]
      omega
  | succ k ih =>
      let chunk := wireTakeTrace bits (2 + n + s + s)
      let rest := wireDropTrace bits (2 + n + s + s)
      let node := unflattenNodeRecordTrace (n := n) (s := s) chunk.1
      let tail := unflattenNodeBitsListTrace (n := n) (s := s) k rest.1
      have hrestSize : rest.1.length ≤ bits.length := by
        dsimp [rest]
        exact wireDropTrace_length_le bits _
      have hchunkSize : chunk.1.length ≤ bits.length := by
        dsimp [chunk]
        exact wireTakeTrace_length_le bits _
      have htakeCost : chunk.2 ≤ bits.length + 1 := by
        dsimp [chunk]
        exact wireTakeTrace_cost_le bits _
      have hdropCost : rest.2 ≤ bits.length + 1 := by
        dsimp [rest]
        exact wireDropTrace_cost_le bits _
      have hnodeCost : node.2 ≤ 8 * (bits.length + 1) := by
        dsimp [node, chunk]
        exact le_trans (unflattenNodeRecordTrace_cost_le
          (wireTakeTrace bits (2 + n + s + s)).1)
          (Nat.mul_le_mul_left 8
            (Nat.succ_le_succ (wireTakeTrace_length_le bits _)))
      have hframe :
          1 + chunk.2 + rest.2 + node.2 ≤ 12 * (bits.length + 1) := by
        omega
      have htail := ih rest.1
      have htail' :
          tail.2 ≤ (k + 1) * (12 * (bits.length + 1)) := by
        dsimp [tail]
        exact le_trans htail
          (Nat.mul_le_mul_left (k + 1)
            (Nat.mul_le_mul_left 12 (Nat.succ_le_succ hrestSize)))
      have hdist :
          (1 + (k + 1)) * (12 * (bits.length + 1)) =
            12 * (bits.length + 1) +
              (k + 1) * (12 * (bits.length + 1)) := by
        rw [Nat.add_mul]
        simp
      have hsum :
          12 * (bits.length + 1) +
              (k + 1) * (12 * (bits.length + 1)) =
            (k + 2) * (12 * (bits.length + 1)) := by
        rw [show k + 2 = 1 + (k + 1) by omega]
        exact hdist.symm
      change 1 + chunk.2 + rest.2 + node.2 + tail.2 ≤
        (k + 2) * (12 * (bits.length + 1))
      omega















































end FbddLow




@[expose] public section

namespace FbddLow















theorem addResidue_zmod {p a b : ℕ} (hp : 0 < p) (ha : a < p) (hb : b < p) :
    addResidue p a b = (((a : ZMod p) + (b : ZMod p)).val) := by
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rw [addResidue, reduceOnce_eq_mod hp (by omega), ZMod.val_add,
    ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb]

theorem subResidue_zmod {p a b : ℕ} (hp : 0 < p) (ha : a < p) (hb : b < p) :
    subResidue p a b = (((a : ZMod p) - (b : ZMod p)).val) := by
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rw [subResidue, reduceOnce_eq_mod hp (by omega)]
  have hcast : ((a + p - b : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    simp
  rw [← ZMod.val_natCast p (a + p - b), hcast]





theorem powTwoResidue_zmod {p i : ℕ} (hp : 0 < p) :
    powTwoResidue p i = ((2 ^ i : ZMod p).val) := by
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  induction i with
  | zero =>
      have hbase : 1 < 2 * p := by omega
      rw [powTwoResidue, reduceOnce_eq_mod hp hbase]
      simp only [pow_zero]
      rw [ZMod.val_one_eq_one_mod]
  | succ i ih =>
      rw [powTwoResidue, addResidue_zmod hp (powTwoResidue_lt hp)
        (powTwoResidue_lt hp), ih, ZMod.natCast_zmod_val]
      have hpow : (2 ^ (i + 1) : ZMod p) =
          (2 ^ i : ZMod p) + (2 ^ i : ZMod p) := by
        rw [pow_succ, mul_comm, two_mul]
      exact congrArg ZMod.val hpow.symm






















end FbddLow




@[expose] public section

namespace FbddLow





theorem mem_decodeBitIndices {n : ℕ} (bits : BitWord) (i : Fin n) :
    i ∈ decodeBitIndices (n := n) bits ↔ bits.getD i.val false = true := by
  simp only [decodeBitIndices, List.mem_filterMap]
  constructor
  · rintro ⟨⟨j, b⟩, hzip, hkeep⟩
    cases b with
    | false => simp at hkeep
    | true =>
      simp at hkeep
      have hji : j = i := hkeep
      subst j
      rw [List.mem_iff_getElem?] at hzip
      rcases hzip with ⟨k, hzip⟩
      rw [List.getElem?_zip_eq_some] at hzip
      rcases hzip with ⟨hidx, hbit⟩
      have hk : k = i.val := by
        have hval := congrArg (Option.map Fin.val) hidx
        have hval' : k < n ∧ k = i.val := by
          simpa [List.finRange] using hval
        exact hval'.2
      have hbit' : bits.toList[i.val]? = some true := by
        simpa [hk] using hbit
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hbit']
      simp
  · intro hbit
    have hlist : bits.toList[i.val]? = some true := by
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList] at hbit
      cases h : bits.toList[i.val]? with
      | none => simp [h] at hbit
      | some b =>
        simp [h] at hbit
        subst b
        rfl
    have hidx : (List.finRange n)[i.val]? = some i := by
      simp [List.finRange]
    have hzip : (i, true) ∈ (List.finRange n).zip bits.toList := by
      rw [List.mem_iff_getElem?]
      refine ⟨i.val, ?_⟩
      rw [List.getElem?_zip_eq_some]
      exact ⟨hidx, hlist⟩
    exact ⟨(i, true), hzip, by rfl⟩

theorem mem_decodeBitIndices_iff_decodeFinsetBits {n : ℕ}
    (bits : BitWord) (i : Fin n) :
    i ∈ decodeBitIndices (n := n) bits ↔ i ∈ decodeFinsetBits (n := n) bits := by
  rw [mem_decodeBitIndices]
  simp [decodeFinsetBits]

















end FbddLow





@[expose] public section

namespace FbddLow

/-- The separately formalized counted search uses the same zero-only steps. -/
theorem publicZeroRun_matches {n : ℕ} (A : SparseBDD.Support n) (δ : ℕ)
    (vars : List (Fin n)) (q : Finset (Fin n) × Finset (Fin n)) :
    (P10ZeroGreedy.zeroRunCount A δ vars q).1 = zeroRunState A δ vars q := by
  induction vars generalizing q with
  | nil => rfl
  | cons i rest ih =>
      cases q with
      | mk U R =>
          change (P10ZeroGreedy.zeroRunCount A δ rest
              (P10ZeroGreedy.zeroStepState A δ U R i)).1 =
            zeroRunState A δ rest (zeroStepState A δ U R i)
          have hs : P10ZeroGreedy.zeroStepState A δ U R i =
              zeroStepState A δ U R i := rfl
          rw [hs]
          exact ih _

/-- Reuse the counted self-reduction to recover the original uncounted
finite-range search result. -/
theorem publicZeroRun_returns_term {n : ℕ} (A : SparseBDD.Support n) (δ : ℕ)
    (h : (degreeCandidates A δ Finset.univ).Nonempty) :
    (zeroRunState A δ (List.finRange n) (Finset.univ, ∅)).1 ∈ A ∧
      ((zeroRunState A δ (List.finRange n) (Finset.univ, ∅)).1).card = δ := by
  have h' : (P10ZeroGreedy.degreeCandidates A δ Finset.univ).Nonempty := h
  have proof := P10ZeroGreedyExtractionTheorem A δ h'
  dsimp only at proof
  rw [publicZeroRun_matches] at proof
  exact ⟨proof.1, proof.2.1⟩




end FbddLow




@[expose] public section

namespace FbddLow




theorem ArrayEncodedDag.toDag_op {n s : ℕ} (E : ArrayEncodedDag n s)
    (j : Fin s) :
    E.toDag.op j = E.opData.getD j.val (.out false) := rfl


theorem ArrayEncodedDag.opData_getD_eq_get {n s : ℕ}
    (E : ArrayEncodedDag n s) (j : Fin s) :
    E.opData.getD j.val (.out false) =
      E.opData[j.val]'(by simpa [E.opSize] using j.isLt) := by
  exact (Array.getElem_eq_getD (SparseBDD.Op.out false)).symm



































theorem memoShiftNatTrace_fst {p i : ℕ} (r : Fin p) :
    (memoShiftNatTrace p i r).1 = memoShiftNat p i r := by
  simp [memoShiftNatTrace, memoShiftNat, powTwoResidueTrace_fst]








theorem memoNextLayerNatCellTrace_fst {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) (prev : MemoLayer)
    (j : Fin s) (k : Fin (d + 1)) (r : Fin p) :
    (memoNextLayerNatCellTrace D Z prev j k r).1 =
      memoGetNat (memoNextLayerNat (d := d) (p := p) D Z prev) j k r := by
  have hkBound : k.val ≤ d := by omega
  cases he : D.op j with
  | out b =>
      simp [memoNextLayerNatCellTrace, memoGetNat, memoNextLayerNat,
        Array.getElem?_ofFn, hkBound, he]
  | test i l u =>
      by_cases hz : i ∈ Z
      · simp [memoNextLayerNatCellTrace, memoGetNat, memoNextLayerNat,
          Array.getElem?_ofFn, hkBound, he, hz, memoGetNatTrace,
          memoShiftNatTrace_fst]
      · by_cases hk : k.val = 0
        · simp [memoNextLayerNatCellTrace, memoGetNat, memoNextLayerNat,
            Array.getElem?_ofFn, hkBound, he, hz, hk, memoGetNatTrace,
            memoShiftNatTrace_fst]
        · have hkFin : k ≠ 0 := by
            intro h
            apply hk
            simpa using congrArg Fin.val h
          simp [memoNextLayerNatCellTrace, memoGetNat, memoNextLayerNat,
            Array.getElem?_ofFn, hkBound, he, hz, hk, hkFin,
            memoGetNatTrace, memoShiftNatTrace_fst]


theorem memoNextLayerNatCellTrace_body {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) (prev : MemoLayer)
    (j : Fin s) (k : Fin (d + 1)) (r : Fin p) :
    (memoNextLayerNatCellTrace D Z prev j k r).1 =
      match D.op j with
      | .out b => if b ∧ k.val = 0 ∧ r.val = 0 then 1 else 0
      | .test i l u =>
          if i ∈ Z then memoGetNat prev l k r else
            memoGetNat prev l k r +
              if k.val = 0 then 0 else
                let k' : Fin (d + 1) := ⟨k.val - 1, by omega⟩
                let shifted := memoShiftNat p i.val r
                memoGetNat prev l k' shifted + memoGetNat prev u k' shifted := by
  have hkBound : k.val ≤ d := by omega
  have h := memoNextLayerNatCellTrace_fst D Z prev j k r
  convert h using 1 <;>
    simp [memoGetNat, memoNextLayerNat, Array.getD_eq_getD_getElem?,
      Array.getElem?_ofFn, hkBound]
  all_goals rfl



























































































































































































































































end FbddLow




@[expose] public section
set_option autoImplicit false

namespace FbddLow
open Finset


























private theorem f2_add_self (x : SparseBDD.F) : x + x = 0 := by
  have h : ∀ y : ZMod 2, y + y = 0 := by decide
  exact h x

private theorem f2_one_add_one : (1 : SparseBDD.F) + 1 = 0 := by decide

private theorem xorSupportSum {n : ℕ} (A B : SparseBDD.Support n)
    (w : SparseBDD.Term n → SparseBDD.F) :
    (∑ S ∈ symmDiff A B, w S) =
      (∑ S ∈ A, w S) + ∑ S ∈ B, w S := by
  rw [Finset.symmDiff_def, Finset.sum_union (by
    apply Finset.disjoint_left.mpr
    intro S hA hB
    exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_sdiff.mp hB).1)]
  have l := Finset.sum_sdiff (f := w)
    (Finset.inter_subset_left (s₁ := A) (s₂ := B))
  have r := Finset.sum_sdiff (f := w)
    (Finset.inter_subset_right (s₁ := A) (s₂ := B))
  rw [Finset.sdiff_inter_self_left] at l
  rw [Finset.sdiff_inter_self_right] at r
  rw [← l, ← r, add_add_add_comm, f2_add_self, add_zero]

private theorem anfSupport_live {n s : ℕ} (D : SparseBDD.Dag n s) :
    ∀ t j, ∀ A ∈ SparseBDD.anfAt D t j, A ⊆ D.live j := by
  intro t
  induction t with
  | zero => simp [SparseBDD.anfAt]
  | succ t ih =>
    intro j
    have hok := D.ok j
    rw [SparseBDD.anfAt]
    cases he : D.op j with
    | out b => cases b <;> simp
    | test i l r =>
      rw [he] at hok
      obtain ⟨_, _, hi, hl, hr⟩ := hok
      intro A hA
      rcases Finset.mem_symmDiff.mp hA with hA | hA
      · exact (ih l A hA.1).trans (hl.trans (Finset.erase_subset _ _))
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA.1
        apply Finset.insert_subset hi
        rcases Finset.mem_symmDiff.mp hB with hB | hB
        · exact (ih l B hB.1).trans (hl.trans (Finset.erase_subset _ _))
        · exact (ih r B hB.1).trans (hr.trans (Finset.erase_subset _ _))

private theorem branchSum {n s : ℕ} (D : SparseBDD.Dag n s) (t : ℕ)
    (i : Fin n) (l r : Fin s)
    (hl : i ∉ D.live l) (hr : i ∉ D.live r)
    (w v : SparseBDD.Term n → SparseBDD.F)
    (hshift : ∀ S, i ∉ S → w (insert i S) = v S) :
    let A := SparseBDD.anfAt D t l
    let B := SparseBDD.anfAt D t r
    (∑ S ∈ symmDiff A ((symmDiff A B).image (insert i)), w S) =
      (∑ S ∈ A, w S) + ((∑ S ∈ A, v S) + ∑ S ∈ B, v S) := by
  intro A B
  have hfree (S) (hS : S ∈ symmDiff A B) : i ∉ S := by
    rcases Finset.mem_symmDiff.mp hS with hS | hS
    · exact fun hi => hl (anfSupport_live D t l S hS.1 hi)
    · exact fun hi => hr (anfSupport_live D t r S hS.1 hi)
  have hinj : Set.InjOn (insert i) (↑(symmDiff A B) : Set (SparseBDD.Term n)) := by
    intro S hS T hT heq
    simpa [hfree S hS, hfree T hT] using
      congrArg (fun U : SparseBDD.Term n => U.erase i) heq
  rw [xorSupportSum, Finset.sum_image hinj, ← xorSupportSum]
  exact congrArg (fun z => (∑ S ∈ A, w S) + z)
    (Finset.sum_congr rfl (fun S hS => hshift S (hfree S hS)))



private theorem anfSupport_eval {n s : ℕ} (D : SparseBDD.Dag n s)
    (x : SparseBDD.X n) : ∀ t j,
    anfEval (SparseBDD.anfAt D t j) x =
      boolToF2 (SparseBDD.readAt D x t j) := by
  intro t
  induction t with
  | zero => simp [SparseBDD.anfAt, SparseBDD.readAt, anfEval, boolToF2]
  | succ t ih =>
    intro j
    have hok := D.ok j
    rw [SparseBDD.anfAt, SparseBDD.readAt]
    cases he : D.op j with
    | out b =>
      cases b <;> simp [anfEval, monomialEval, boolToF2]
    | test i l r =>
      rw [he] at hok
      obtain ⟨_, _, _, hl, hr⟩ := hok
      have ihL : (∑ S ∈ SparseBDD.anfAt D t l, monomialEval x S) =
          boolToF2 (SparseBDD.readAt D x t l) := ih l
      have ihR : (∑ S ∈ SparseBDD.anfAt D t r, monomialEval x S) =
          boolToF2 (SparseBDD.readAt D x t r) := ih r
      have hz := branchSum D t i l r
        (fun h => Finset.notMem_erase _ _ (hl h))
        (fun h => Finset.notMem_erase _ _ (hr h))
        (monomialEval x) (fun S => boolToF2 (x i) * monomialEval x S)
        (fun S hS => Finset.prod_insert hS)
      dsimp only at hz ⊢
      unfold anfEval
      rw [hz, ← Finset.mul_sum, ← Finset.mul_sum, ihL, ihR]
      cases hx : x i <;> simp [boolToF2, f2_add_self, f2_one_add_one, ← add_assoc]

theorem eval_nonzero_contains_monomial {n : ℕ} (A : SparseBDD.Support n)
    (x : SparseBDD.X n) (h : anfEval A x ≠ 0) :
    ∃ T ∈ A, T ⊆ ones x := by
  by_contra hn
  push Not at hn
  apply h
  unfold anfEval
  apply Finset.sum_eq_zero
  intro T hT
  have hnot : ¬ T ⊆ ones x := fun hsub => hn T hT hsub
  obtain ⟨i, hiT, hiOnes⟩ := Finset.not_subset.mp hnot
  have hfalse : x i = false := by
    have hnot : x i ≠ true := by simpa [ones] using hiOnes
    cases hxi : x i <;> simp_all
  exact Finset.prod_eq_zero hiT (by simp [hfalse])



/-- The difference ANF evaluates nonzero exactly on inputs where the two FBDDs
disagree. -/
theorem diff_anf_eval_iff_disagreement {n s m : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) (x : SparseBDD.X n) :
    anfEval (SparseBDD.diff D G) x ≠ 0 ↔ SparseBDD.eval D x ≠ SparseBDD.eval G x := by
  change anfEval
      (symmDiff (SparseBDD.anfAt D s D.root)
        (SparseBDD.anfAt G m G.root)) x ≠ 0 ↔
      SparseBDD.readAt D x s D.root ≠ SparseBDD.readAt G x m G.root
  unfold anfEval
  rw [xorSupportSum]
  have hD : (∑ S ∈ SparseBDD.anfAt D s D.root, monomialEval x S) =
      boolToF2 (SparseBDD.readAt D x s D.root) := anfSupport_eval D x s D.root
  have hG : (∑ S ∈ SparseBDD.anfAt G m G.root, monomialEval x S) =
      boolToF2 (SparseBDD.readAt G x m G.root) := anfSupport_eval G x m G.root
  rw [hD, hG]
  cases hd : SparseBDD.readAt D x s D.root <;>
    cases hg : SparseBDD.readAt G x m G.root <;>
    simp [boolToF2, hd, hg, f2_one_add_one]






































end FbddLow





















@[expose] public section

namespace FbddLow







private theorem zeroFilter_symmDiff {n : ℕ} (A B : SparseBDD.Support n)
    (Z : Finset (Fin n)) :
    zeroFilterSupport (symmDiff A B) Z =
      symmDiff (zeroFilterSupport A Z) (zeroFilterSupport B Z) := by
  ext T
  by_cases hP : ∀ i ∈ Z, i ∉ T
  · by_cases hA : T ∈ A <;> by_cases hB : T ∈ B <;>
      simp [zeroFilterSupport, hP, hA, hB, Finset.mem_symmDiff]
  · simp [zeroFilterSupport, hP, Finset.mem_symmDiff]

private theorem zeroFilter_image_insert {n : ℕ} (A : SparseBDD.Support n)
    (i : Fin n) (Z : Finset (Fin n)) :
    zeroFilterSupport (A.image (insert i)) Z =
      if i ∈ Z then ∅ else (zeroFilterSupport A Z).image (insert i) := by
  by_cases hi : i ∈ Z
  · ext T
    simp only [if_pos hi]
    constructor
    · intro h
      rcases Finset.mem_filter.mp h with ⟨himage, havoid⟩
      rcases Finset.mem_image.mp himage with ⟨S, hS, rfl⟩
      exact False.elim (havoid i hi (Finset.mem_insert_self i S))
    · intro h
      simp at h
  · ext T
    simp only [if_neg hi]
    constructor
    · intro h
      rcases Finset.mem_filter.mp h with ⟨himage, havoid⟩
      rcases Finset.mem_image.mp himage with ⟨S, hS, rfl⟩
      have havoidS : ∀ z ∈ Z, z ∉ S := by
        intro z hz hzs
        exact havoid z hz (Finset.mem_insert_of_mem hzs)
      have hS' : S ∈ zeroFilterSupport A Z := by
        exact Finset.mem_filter.mpr ⟨hS, havoidS⟩
      exact Finset.mem_image.mpr ⟨S, hS', rfl⟩
    · intro h
      rcases Finset.mem_image.mp h with ⟨S, hS, rfl⟩
      rcases Finset.mem_filter.mp hS with ⟨hA, havoidS⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨S, hA, rfl⟩, ?_⟩
      intro z hz hzT
      rcases Finset.mem_insert.mp hzT with hzi | hzS
      · exact hi (hzi ▸ hz)
      · exact havoidS z hz hzS

private theorem zeroFilter_symmDiff_insert {n : ℕ}
    (A B : SparseBDD.Support n) (i : Fin n) (Z : Finset (Fin n)) :
    zeroFilterSupport
        (symmDiff A ((symmDiff A B).image (insert i))) Z =
      if i ∈ Z then zeroFilterSupport A Z else
        symmDiff (zeroFilterSupport A Z)
          ((symmDiff (zeroFilterSupport A Z) (zeroFilterSupport B Z)).image
            (insert i)) := by
  rw [zeroFilter_symmDiff, zeroFilter_image_insert, zeroFilter_symmDiff]
  by_cases hi : i ∈ Z <;> simp [hi]

theorem zeroRestrictedAnfAt_eq_zeroFilter {n s : ℕ}
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) :
    ∀ t j, zeroRestrictedAnfAt D Z t j =
      zeroFilterSupport (SparseBDD.anfAt D t j) Z := by
  intro t
  induction t with
  | zero => simp [zeroRestrictedAnfAt, zeroFilterSupport, SparseBDD.anfAt]
  | succ t ih =>
      intro j
      cases he : D.op j with
      | out b =>
          cases b with
          | false =>
              simp [zeroRestrictedAnfAt, zeroFilterSupport,
                SparseBDD.anfAt, he]
          | true =>
              ext T
              simp [zeroRestrictedAnfAt, zeroFilterSupport,
                SparseBDD.anfAt, he]
              by_cases hT : T = ∅ <;> simp [hT]
      | test i l u =>
          simp only [zeroRestrictedAnfAt, SparseBDD.anfAt, he]
          by_cases hi : i ∈ Z
          · simp [hi, ih l, zeroFilter_symmDiff_insert]
          · simp [hi, ih l, ih u, zeroFilter_symmDiff_insert]

private theorem restrictedF2_add_self (x : SparseBDD.F) : x + x = 0 := by
  have h : ∀ y : ZMod 2, y + y = 0 := by decide
  exact h x

private theorem restrictedXorSupportSum {n : ℕ} (A B : SparseBDD.Support n)
    (w : SparseBDD.Term n → SparseBDD.F) :
    (∑ S ∈ symmDiff A B, w S) =
      (∑ S ∈ A, w S) + ∑ S ∈ B, w S := by
  rw [Finset.symmDiff_def, Finset.sum_union (by
    apply Finset.disjoint_left.mpr
    intro S hA hB
    exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_sdiff.mp hB).1)]
  have l := Finset.sum_sdiff (f := w)
    (Finset.inter_subset_left (s₁ := A) (s₂ := B))
  have r := Finset.sum_sdiff (f := w)
    (Finset.inter_subset_right (s₁ := A) (s₂ := B))
  rw [Finset.sdiff_inter_self_left] at l
  rw [Finset.sdiff_inter_self_right] at r
  rw [← l, ← r, add_add_add_comm, restrictedF2_add_self, add_zero]

private theorem restrictedCodeInsert {n : ℕ} (S : SparseBDD.Term n)
    (i : Fin n) (hi : i ∉ S) :
    SparseBDD.code (insert i S) = SparseBDD.code S + 2^i.val := by
  unfold SparseBDD.code
  rw [Finset.sum_insert hi]
  omega

private theorem branchSumGeneric {n : ℕ} (A B : SparseBDD.Support n)
    (i : Fin n) (hA : ∀ S ∈ A, i ∉ S) (hB : ∀ S ∈ B, i ∉ S)
    (w v : SparseBDD.Term n → SparseBDD.F)
    (hshift : ∀ S, i ∉ S → w (insert i S) = v S) :
    (∑ S ∈ symmDiff A ((symmDiff A B).image (insert i)), w S) =
      (∑ S ∈ A, w S) + ((∑ S ∈ A, v S) + ∑ S ∈ B, v S) := by
  have hfree (S) (hS : S ∈ symmDiff A B) : i ∉ S := by
    rcases Finset.mem_symmDiff.mp hS with hS | hS
    · exact hA S hS.1
    · exact hB S hS.1
  have hinj : Set.InjOn (insert i) (↑(symmDiff A B) : Set (SparseBDD.Term n)) := by
    intro S hS T hT heq
    simpa [hfree S hS, hfree T hT] using
      congrArg (fun U : SparseBDD.Term n => U.erase i) heq
  rw [restrictedXorSupportSum, Finset.sum_image hinj,
    ← restrictedXorSupportSum]
  exact congrArg (fun z => (∑ S ∈ A, w S) + z)
    (Finset.sum_congr rfl (fun S hS => hshift S (hfree S hS)))

private theorem zeroRestricted_live {n s : ℕ} (D : SparseBDD.Dag n s)
    (Z : Finset (Fin n)) : ∀ t j S, S ∈ zeroRestrictedAnfAt D Z t j →
      S ⊆ D.live j := by
  intro t
  induction t with
  | zero => simp [zeroRestrictedAnfAt]
  | succ t ih =>
      intro j S hS
      have hok := D.ok j
      cases he : D.op j with
      | out b =>
          rw [he] at hok
          cases b <;> simp [zeroRestrictedAnfAt, he] at hS
          subst S
          simp [hok]
      | test i l u =>
          rw [he] at hok
          obtain ⟨_, _, hi, hl, hu⟩ := hok
          by_cases hzero : i ∈ Z
          · simp [zeroRestrictedAnfAt, he, hzero] at hS
            exact (ih l S hS).trans (hl.trans (Finset.erase_subset _ _))
          · simp [zeroRestrictedAnfAt, he, hzero] at hS
            rcases Finset.mem_symmDiff.mp hS with hA | hA
            · exact (ih l S hA.1).trans (hl.trans (Finset.erase_subset _ _))
            · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hA.1
              apply Finset.insert_subset hi
              rcases Finset.mem_symmDiff.mp hT with hT | hT
              · exact (ih l T hT.1).trans (hl.trans (Finset.erase_subset _ _))
              · exact (ih u T hT.1).trans (hu.trans (Finset.erase_subset _ _))

/-- The zero-restricted bottom-up table computes the exact degree/residue
coefficients of the zero-restricted ANF support. -/
theorem uSlotsRestricted_correct {n s : ℕ}
    (D : SparseBDD.Dag n s) (p : ℕ) (Z : Finset (Fin n)) :
    ∀ t j k r, uSlotsRestricted D p Z t j k r =
      uDegreeResidue (zeroRestrictedAnfAt D Z t j) p k r := by
  intro t
  induction t with
  | zero =>
      intro j k r
      simp [uSlotsRestricted, uDegreeResidue, zeroRestrictedAnfAt]
  | succ t ih =>
      intro j k r
      have hok := D.ok j
      rw [uSlotsRestricted.eq_def, zeroRestrictedAnfAt]
      simp only [Nat.add_succ]
      cases he : D.op j with
      | out b =>
          cases b <;> cases k <;>
            simp [uSlotsRestricted, uDegreeResidue, layerWeight,
              zeroRestrictedAnfAt, SparseBDD.code, eq_comm] <;> rfl
      | test i l u =>
          rw [he] at hok
          obtain ⟨_, _, _, hl, hu⟩ := hok
          by_cases hzero : i ∈ Z
          · simp only [he, if_pos hzero]
            exact ih l k r
          · simp only [he, if_neg hzero]
            cases k with
            | zero =>
                have hz := branchSumGeneric
                  (zeroRestrictedAnfAt D Z t l)
                  (zeroRestrictedAnfAt D Z t u) i
                  (fun S hS hi => Finset.notMem_erase _ _
                    (hl ((zeroRestricted_live D Z t l S hS) hi)))
                  (fun S hS hi => Finset.notMem_erase _ _
                    (hu ((zeroRestricted_live D Z t u S hS) hi)))
                  (layerWeight p 0 r) (fun _ => 0) (by
                    intro S hS
                    simp [layerWeight, restrictedCodeInsert S i hS,
                      Finset.card_insert_of_notMem hS])
                have ihL : uSlotsRestricted D p Z t l 0 r =
                    (∑ S ∈ zeroRestrictedAnfAt D Z t l,
                      layerWeight p 0 r S) := by
                  simpa [uDegreeResidue] using ih l 0 r
                unfold uDegreeResidue
                rw [hz, ihL]
                simp [layerWeight]
            | succ k =>
                have hz := branchSumGeneric
                  (zeroRestrictedAnfAt D Z t l)
                  (zeroRestrictedAnfAt D Z t u) i
                  (fun S hS hi => Finset.notMem_erase _ _
                    (hl ((zeroRestricted_live D Z t l S hS) hi)))
                  (fun S hS hi => Finset.notMem_erase _ _
                    (hu ((zeroRestricted_live D Z t u S hS) hi)))
                  (layerWeight p (k + 1) r)
                  (layerWeight p k (r - (2^i.val : ZMod p))) (by
                    intro S hS
                    have hres :
                        ((SparseBDD.code S : ZMod p) +
                          (2^i.val : ZMod p) = r) ↔
                          (SparseBDD.code S : ZMod p) =
                            r - (2^i.val : ZMod p) :=
                      eq_sub_iff_add_eq.symm
                    simp [layerWeight, restrictedCodeInsert S i hS,
                      Finset.card_insert_of_notMem hS, Nat.cast_add,
                      Nat.cast_pow, Nat.cast_ofNat, hres])
                have ihL0 : uSlotsRestricted D p Z t l (k + 1) r =
                    (∑ S ∈ zeroRestrictedAnfAt D Z t l,
                      layerWeight p (k + 1) r S) := by
                  simpa [uDegreeResidue] using ih l (k + 1) r
                have ihL1 : uSlotsRestricted D p Z t l k
                    (r - (2^i.val : ZMod p)) =
                    (∑ S ∈ zeroRestrictedAnfAt D Z t l,
                      layerWeight p k (r - (2^i.val : ZMod p)) S) := by
                  simpa [uDegreeResidue] using
                    ih l k (r - (2^i.val : ZMod p))
                have ihR1 : uSlotsRestricted D p Z t u k
                    (r - (2^i.val : ZMod p)) =
                    (∑ S ∈ zeroRestrictedAnfAt D Z t u,
                      layerWeight p k (r - (2^i.val : ZMod p)) S) := by
                  simpa [uDegreeResidue] using
                    ih u k (r - (2^i.val : ZMod p))
                unfold uDegreeResidue
                rw [hz]
                simp only [Nat.succ_ne_zero, Nat.succ_sub_one, if_false]
                rw [ihL0, ihL1, ihR1]

/-- Filtering to terms avoiding the zero-set commutes with degree truncation. -/
theorem lowPart_zeroFilterSupport {n : ℕ}
    (A : SparseBDD.Support n) (Z : Finset (Fin n)) (d : ℕ) :
    lowPart (zeroFilterSupport A Z) d =
      zeroFilterSupport (lowPart A d) Z := by
  ext T
  simp [lowPart, zeroFilterSupport, and_assoc, and_left_comm, and_comm]

/-- Zero restrictions cannot increase the low-degree support count. -/
theorem zeroFilterSupport_lowPart_card_le {n : ℕ}
    (A : SparseBDD.Support n) (Z : Finset (Fin n)) (d : ℕ) :
    (lowPart (zeroFilterSupport A Z) d).card ≤ (lowPart A d).card := by
  rw [lowPart_zeroFilterSupport]
  exact Finset.card_filter_le _ _



theorem zeroRestrictedDiff_eq_zeroFilter {n s m : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (Z : Finset (Fin n)) :
    zeroRestrictedDiff D G Z =
      zeroFilterSupport (SparseBDD.diff D G) Z := by
  unfold zeroRestrictedDiff SparseBDD.diff
  rw [zeroRestrictedAnfAt_eq_zeroFilter D Z s D.root,
    zeroRestrictedAnfAt_eq_zeroFilter G Z m G.root]
  exact (zeroFilter_symmDiff _ _ _).symm

theorem zeroRestrictedDiff_lowPart_card_le {n s m : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (Z : Finset (Fin n)) (d : ℕ) :
    (lowPart (zeroRestrictedDiff D G Z) d).card ≤
      (lowPart (SparseBDD.diff D G) d).card := by
  rw [zeroRestrictedDiff_eq_zeroFilter]
  exact zeroFilterSupport_lowPart_card_le _ _ _









/-- Nonempty exact-degree support yields a nonzero residue at that same
degree when its exponent codes are collision-free in the low-degree slice. -/
theorem uDegreeResidue_nonzero_of_injective {n : ℕ}
    (A : SparseBDD.Support n) (δ p : ℕ)
    (hexact : (A.filter (fun T => T.card = δ)).Nonempty)
    (hinj : Set.InjOn
      (fun T : SparseBDD.Term n => (SparseBDD.code T : ZMod p))
      (lowPart A δ : Set (SparseBDD.Term n))) :
    ∃ r : ZMod p, uDegreeResidue A p δ r ≠ 0 := by
  obtain ⟨S, hS⟩ := hexact
  rcases Finset.mem_filter.mp hS with ⟨hSA, hdegree⟩
  have hSlow : S ∈ lowPart A δ :=
    Finset.mem_filter.mpr ⟨hSA, hdegree ▸ le_rfl⟩
  refine ⟨(SparseBDD.code S : ZMod p), ?_⟩
  unfold uDegreeResidue
  rw [Finset.sum_eq_single_of_mem S hSA]
  · simp [layerWeight, hdegree]
  · intro T hT hne
    by_cases hTk : T.card = δ
    · have hTlow : T ∈ lowPart A δ :=
        Finset.mem_filter.mpr ⟨hT, hTk ▸ le_rfl⟩
      have hcode : (SparseBDD.code T : ZMod p) ≠
          (SparseBDD.code S : ZMod p) := by
        intro heq
        exact hne (hinj hTlow hSlow heq)
      simp [layerWeight, hTk, hcode]
    · simp [layerWeight, hTk]



theorem uDiffDegreeSlotsRestricted_eq_uDegreeResidue {n s m : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (Z : Finset (Fin n)) (δ p : ℕ) (r : ZMod p) :
    uDiffDegreeSlotsRestricted D G Z δ p r =
      uDegreeResidue (zeroRestrictedDiff D G Z) p δ r := by
  unfold uDiffDegreeSlotsRestricted
  rw [uSlotsRestricted_correct D p Z s D.root δ r,
    uSlotsRestricted_correct G p Z m G.root δ r]
  unfold uDegreeResidue zeroRestrictedDiff
  exact (restrictedXorSupportSum
    (zeroRestrictedAnfAt D Z s D.root)
    (zeroRestrictedAnfAt G Z m G.root) (layerWeight p δ r)).symm







end FbddLow




@[expose] public section

namespace FbddLow

/-- The collision-free modulus bound, reused from the accepted public proof. -/
theorem separateSupportFromPublic {n : ℕ} (A : SparseBDD.Support n) (k : ℕ)
    (hcard : A.card ≤ k) :
    ∃ p, 1 ≤ p ∧ p ≤ SparseBDD.cap n k ∧
      Set.InjOn (fun S : SparseBDD.Term n =>
        (SparseBDD.code S : ZMod p)) (A : Set (SparseBDD.Term n)) := by
  exact P10SparseModuloSeparationTheorem n k A hcard



end FbddLow




@[expose] public section

namespace FbddLow





















theorem minimum_support_term_indicator_eval_nonzero {n : ℕ}
    (A : SparseBDD.Support n) (S : SparseBDD.Term n)
    (hS : S ∈ A) (hmin : ∀ T ∈ A, S.card ≤ T.card) :
    anfEval A (indicator S) ≠ 0 := by
  unfold anfEval
  rw [Finset.sum_eq_single_of_mem S hS]
  · have hmono : monomialEval (indicator S) S = 1 := by
      unfold monomialEval
      apply Finset.prod_eq_one
      intro i hi
      simp [indicator, hi]
    rw [hmono]
    exact one_ne_zero
  · intro T hT hne
    have hnot : ¬ T ⊆ S := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (hmin T hT))
    obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp hnot
    exact Finset.prod_eq_zero hiT (by simp [indicator, hiS])







end FbddLow





@[expose] public section

namespace FbddLow.BinaryOps



theorem memoShiftBitTrace_value {p : ℕ} (i : ℕ) (r : Fin p) :
    value (memoShiftBitTrace i r).1 = (memoShiftNat p i r).val := by
  have hp : 0 < value p.bits := by simpa [value_bits] using Fin.pos r
  have h := shiftBitsTrace_value p.bits r.val.bits i hp
  simpa [memoShiftBitTrace, value_bits, memoShiftNat] using h






end FbddLow.BinaryOps





@[expose] public section

namespace FbddLow.BinaryStorage





theorem readAt_tableBits (table : MemoLayer) (j : ℕ) :
    readAt (tableBits table) j = planeBits (table.getD j #[]) := by
  unfold tableBits
  rw [readAt_map planeBits (by rfl)]
  rw [readAt_getElem]
  change planeBits ((table.toList[j]?).getD #[]) = _
  simp [Array.getD_eq_getD_getElem?]

theorem readAt_planeBits (plane : Array (Array SparseBDD.F)) (k : ℕ) :
    readAt (planeBits plane) k = rowBits (plane.getD k #[]) := by
  unfold planeBits
  rw [readAt_map rowBits (by rfl)]
  rw [readAt_getElem]
  change rowBits ((plane.toList[k]?).getD #[]) = _
  simp [Array.getD_eq_getD_getElem?]







theorem oneHotIndexTrace_value (i : ℕ) :
    (oneHotIndexTrace i).1 = oneHotIndex i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [oneHotIndexTrace, oneHotIndex, List.replicate_succ, ih]

theorem oneHotIndexTrace_cost (i : ℕ) : (oneHotIndexTrace i).2 = i + 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [oneHotIndexTrace, ih]

theorem oneHotIndex_length (i : ℕ) : (oneHotIndex i).length = i + 1 := by
  simp [oneHotIndex]

theorem oneHotIndex_head (i : ℕ) :
    (oneHotIndex i).headD false = decide (i = 0) := by
  cases i <;> simp [oneHotIndex, List.replicate_succ]

theorem oneHotIndex_tail_succ (i : ℕ) :
    (oneHotIndex (i + 1)).tail = oneHotIndex i := by
  simp [oneHotIndex, List.replicate_succ]



theorem zeroBits_read {n : ℕ} (Z : Finset (Fin n)) (i : Fin n) :
    (readTrace (zeroBits Z) (oneHotIndex i.val)).1 = decide (i ∈ Z) := by
  simp only [oneHotIndex, readTrace_oneHot, readAt_getElem]
  simp [zeroBits, i.isLt]

theorem getMemoBitTrace_correct {s d p : ℕ} (table : MemoLayer)
    (j : Fin s) (k : Fin (d + 1)) (r : Fin p) :
    (getMemoBitTrace (tableBits table) (oneHotIndex j.val)
      (oneHotIndex k.val) (oneHotIndex r.val)).1 = fieldToBit (memoGetNat table j k r) := by
  simp only [getMemoBitTrace, oneHotIndex, readTrace_oneHot]
  rw [readAt_tableBits, readAt_planeBits, readAt_getElem]
  change (((rowBits ((table.getD j.val #[]).getD k.val #[]))[r.val]?).getD false) = _
  rw [rowBits_getElem]
  rfl

theorem getMemoBitTrace_cost_le (table : List (List (List Bool))) (j k r : List Bool) :
    (getMemoBitTrace table j k r).2 ≤
      2 * (j.length + k.length + r.length + 3) + 3 := by
  have hj := readTrace_cost_le table j
  have hk := readTrace_cost_le (readTrace table j).1 k
  have hr := readTrace_cost_le (readTrace (readTrace table j).1 k).1 r
  dsimp only [getMemoBitTrace]
  omega












end FbddLow.BinaryStorage




@[expose] public section

namespace FbddLow

theorem nodeTrace_output_length {n s : ℕ} (k : ℕ) (bits : List Bool)
    (xs : List (NodeBits n s))
    (h : (unflattenNodeBitsListTrace (n := n) (s := s) k bits).1 = some xs) :
    xs.length = k := by
  induction k generalizing bits xs with
  | zero =>
      simp only [unflattenNodeBitsListTrace] at h
      split at h <;> simp_all
  | succ k ih =>
      cases hn : (unflattenNodeRecordTrace (n := n) (s := s)
          (wireTakeTrace bits (2 + n + s + s)).1).1 with
      | none => simp [unflattenNodeBitsListTrace, hn] at h
      | some node =>
          cases ht : (unflattenNodeBitsListTrace (n := n) (s := s) k
              (wireDropTrace bits (2 + n + s + s)).1).1 with
          | none => simp [unflattenNodeBitsListTrace, hn, ht] at h
          | some tail =>
              have heq : node :: tail = xs := by
                simpa [unflattenNodeBitsListTrace, hn, ht] using h
              subst xs
              have htail := ih (wireDropTrace bits (2 + n + s + s)).1 tail ht
              simp [htail]

theorem wordTrace_output_length (width k : ℕ) (bits : List Bool)
    (xs : List BitWord) (h : (unflattenWordListTrace width k bits).1 = some xs) :
    xs.length = k := by
  induction k generalizing bits xs with
  | zero =>
      simp only [unflattenWordListTrace] at h
      split at h <;> simp_all
  | succ k ih =>
      cases ht : (unflattenWordListTrace width k (wireDropTrace bits width).1).1 with
      | none => simp [unflattenWordListTrace, ht] at h
      | some tail =>
          have heq : (wireTakeTrace bits width).1.toArray :: tail = xs := by
            simpa [unflattenWordListTrace, ht] using h
          subst xs
          have htail := ih (wireDropTrace bits width).1 tail ht
          simp [htail]

/-- Bound the actions explicitly counted by the current top-level chunk
parser. It does not by itself account for later DAG validation. -/
theorem unflattenDagBitsTrace_cost_le {n s : ℕ} (flat : List Bool) :
    (unflattenDagBitsTrace (n := n) (s := s) flat).2 ≤
      (s + 1) * 16 * (flat.length + 1) + 6 * (flat.length + 1) + 2 * s := by
  let root := wireTakeTrace flat s
  let rest := wireDropTrace flat s
  let nodes := wireTakeTrace rest.1 (s * (2 + n + s + s))
  let lives := wireDropTrace rest.1 (s * (2 + n + s + s))
  let ops := unflattenNodeBitsListTrace (n := n) (s := s) s nodes.1
  let words := unflattenWordListTrace n s lives.1
  have hrootlen : root.1.length ≤ flat.length := wireTakeTrace_length_le flat s
  have hrlen : rest.1.length ≤ flat.length := wireDropTrace_length_le flat s
  have hnlen : nodes.1.length ≤ flat.length :=
    le_trans (wireTakeTrace_length_le rest.1 _) hrlen
  have hwlen : lives.1.length ≤ flat.length :=
    le_trans (wireDropTrace_length_le rest.1 _) hrlen
  have hroot : root.2 ≤ flat.length + 1 := wireTakeTrace_cost_le flat s
  have hrest : rest.2 ≤ flat.length + 1 := wireDropTrace_cost_le flat s
  have hn : nodes.2 ≤ flat.length + 1 :=
    le_trans (wireTakeTrace_cost_le rest.1 _) (by omega)
  have hw : lives.2 ≤ flat.length + 1 :=
    le_trans (wireDropTrace_cost_le rest.1 _) (by omega)
  have hops : ops.2 ≤ (s + 1) * (12 * (flat.length + 1)) :=
    le_trans (unflattenNodeBitsListTrace_cost_le s nodes.1)
      (Nat.mul_le_mul_left (s + 1) (Nat.mul_le_mul_left 12 (by omega)))
  have hwords : words.2 ≤ (s + 1) * (4 * (flat.length + 1)) :=
    le_trans (unflattenWordListTrace_cost_le n s lives.1)
      (Nat.mul_le_mul_left (s + 1) (Nat.mul_le_mul_left 4 (by omega)))
  have hconv : (match ops.1, words.1 with
      | some opList, some wordList => opList.length + wordList.length
      | _, _ => 0) ≤ 2 * s := by
    cases ho : ops.1 with
    | none => simp
    | some os =>
      cases hw' : words.1 with
      | none => simp
      | some ws =>
        have hoLen : os.length = s := nodeTrace_output_length s nodes.1 os ho
        have hwLen : ws.length = s := wordTrace_output_length n s lives.1 ws hw'
        simp [hoLen, hwLen]
        omega
  simp only [unflattenDagBitsTrace]
  split
  · change flat.length + 1 + root.2 + rest.2 + nodes.2 + lives.2 + ops.2 + words.2 +
      root.1.length + (match ops.1, words.1 with
        | some opList, some wordList => opList.length + wordList.length
        | _, _ => 0) ≤ _
    nlinarith
  · nlinarith





end FbddLow




@[expose] public section

namespace FbddLow



theorem subsetBitsTrace_cost (xs ys : List Bool)
    (hlen : xs.length = ys.length) :
    (subsetBitsTrace xs ys).2 = 5 * xs.length + 1 := by
  induction xs generalizing ys with
  | nil =>
      cases ys <;> simp_all [subsetBitsTrace]
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          have ht : xs.length = ys.length := by simpa using hlen
          simp only [subsetBitsTrace, List.length_cons, ih ys ht]
          omega











theorem rawSubsetBitsTrace_cost {n : ℕ} (a b : BitWord)
    (ha : a.size = n) (hb : b.size = n) :
    (subsetBitsTrace a.toList b.toList).2 = 5 * n + 1 := by
  have hlen : a.toList.length = b.toList.length := by simp [ha, hb]
  simpa [ha] using subsetBitsTrace_cost a.toList b.toList hlen





theorem rawSubsetWithCopyTrace_cost {n : ℕ} (a b : BitWord)
    (ha : a.size = n) (hb : b.size = n) :
    (rawSubsetWithCopyTrace a b).2 = 7 * n + 1 := by
  simp [rawSubsetWithCopyTrace, ha, hb, rawSubsetBitsTrace_cost a b ha hb]
  omega





theorem clearMaskBitsTrace_cost (xs mask : List Bool)
    (hlen : xs.length = mask.length) :
    (clearMaskBitsTrace xs mask).2 = 3 * xs.length + 1 := by
  induction xs generalizing mask with
  | nil => cases mask <;> simp_all [clearMaskBitsTrace]
  | cons a as ih =>
      cases mask with
      | nil => simp at hlen
      | cons m ms =>
          have ht : as.length = ms.length := by simpa using hlen
          simp only [clearMaskBitsTrace, List.length_cons, ih ms ht]
          omega







theorem rawSubsetEraseTrace_cost {n : ℕ} (child parent : BitWord)
    (i : Fin n) (hc : child.size = n) (hp : parent.size = n) :
    (rawSubsetEraseTrace child parent (encodeFinBits i)).2 = 11 * n + 2 := by
  have hlen : parent.toList.length = (encodeFinBits i).toList.length := by
    simp [hp, encodeFinBits_size]
  have hclear := clearMaskBitsTrace_cost parent.toList (encodeFinBits i).toList hlen
  have hout : (clearMaskBitsTrace parent.toList (encodeFinBits i).toList).1.length = n := by
    rw [clearMaskBitsTrace_value]
    simp [hp, encodeFinBits_size]
  have hcompare : child.toList.length =
      (clearMaskBitsTrace parent.toList (encodeFinBits i).toList).1.length := by
    simp [hc, hout]
  have hsubset := subsetBitsTrace_cost child.toList
    (clearMaskBitsTrace parent.toList (encodeFinBits i).toList).1 hcompare
  simp only [rawSubsetEraseTrace, hc, hp, encodeFinBits_size]
  simp [hp] at hclear
  simp [hc] at hsubset
  omega















end FbddLow






@[expose] public section

namespace FbddLow

private theorem natTableGetD_ofFn {α : Type} {n : ℕ}
    (f : Fin n → α) (i : Fin n) (fallback : α) :
    (Array.ofFn f).getD i.val fallback = f i := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]

private theorem finResidueZMod_zero_iff {p : ℕ} (r : Fin p) :
    (r.val : ZMod p) = 0 ↔ r.val = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  constructor
  · intro hdiv
    by_contra hne
    have hrpos : 0 < r.val := Nat.pos_of_ne_zero hne
    have hp_le : p ≤ r.val := Nat.le_of_dvd hrpos hdiv
    omega
  · intro h
    simp [h]





theorem memoShiftNat_zmod {p : ℕ} (hp : 0 < p) (i : ℕ) (r : Fin p) :
    ((memoShiftNat p i r).val : ZMod p) =
      (r.val : ZMod p) - (2 ^ i : ZMod p) := by
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hpow : (powTwoResidue p i : ZMod p) = (2 ^ i : ZMod p) := by
    rw [powTwoResidue_zmod (p := p) (i := i) hp]
    exact ZMod.natCast_zmod_val (2 ^ i : ZMod p)
  rw [memoShiftNat, Fin.val_mk]
  rw [subResidue_zmod hp r.isLt
    (powTwoResidue_lt (p := p) (i := i) hp), hpow]
  exact ZMod.natCast_zmod_val ((r.val : ZMod p) - (2 ^ i : ZMod p))





theorem memoNextLayerNat_correct {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) (t : ℕ)
    (prev : MemoLayer)
    (hprev : ∀ j (k : Fin (d + 1)) (r : Fin p),
      memoGetNat prev j k r =
        uSlotsRestricted D p Z t j k.val (r.val : ZMod p)) :
    ∀ j (k : Fin (d + 1)) (r : Fin p),
      memoGetNat (memoNextLayerNat (d := d) (p := p) D Z prev) j k r =
        uSlotsRestricted D p Z (t + 1) j k.val (r.val : ZMod p) := by
  intro j k r
  have hp : 0 < p := NeZero.pos p
  cases he : D.op j with
  | out b =>
      unfold memoGetNat
      simp only [memoNextLayerNat, natTableGetD_ofFn]
      rw [uSlotsRestricted.eq_def]
      simp [Array.getElem?_ofFn, he, r.isLt, finResidueZMod_zero_iff]
  | test i l u =>
      unfold memoGetNat
      simp only [memoNextLayerNat, natTableGetD_ofFn]
      rw [uSlotsRestricted.eq_def]
      simp only [Nat.add_succ]
      simp [Array.getElem?_ofFn, he]
      by_cases hzero : i ∈ Z
      · simp [hzero, hprev, he]
      · by_cases hk : k.val = 0
        · simp [hzero, hk, Fin.ext_iff, hprev, he]
        · have hk' : k.val - 1 < d + 1 := by omega
          let k' : Fin (d + 1) := ⟨k.val - 1, hk'⟩
          have hL0 := hprev l k r
          have hshift := memoShiftNat_zmod hp i.val r
          have hL1 := hprev l k' (memoShiftNat p i.val r)
          have hR1 := hprev u k' (memoShiftNat p i.val r)
          simp [hzero, hk, Fin.ext_iff, hL0, hL1, hR1, hshift, he, k']













theorem memoLayersNat_correct {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) :
    ∀ t j (k : Fin (d + 1)) (r : Fin p),
      memoGetNat (memoLayersNat (d := d) (p := p) D Z t) j k r =
        uSlotsRestricted D p Z t j k.val (r.val : ZMod p) := by
  intro t
  induction t with
  | zero =>
      intro j k r
      unfold memoGetNat
      simp only [memoLayersNat, natTableGetD_ofFn]
      rw [uSlotsRestricted.eq_def]
  | succ t ih =>
      intro j k r
      change memoGetNat
        (memoNextLayerNat (d := d) (p := p) D Z
          (memoLayersNat (d := d) (p := p) D Z t)) j k r = _
      apply memoNextLayerNat_correct
      intro j' k' r'
      exact ih j' k' r'









end FbddLow




@[expose] public section

namespace FbddLow



theorem scanOneHotList_cost (N : Nat) (xs : List Bool) (position count : Nat)
    (first : Option Nat) :
    (scanOneHotList N xs position count first).2 =
      (4 + 2 * (N + 1)) * xs.length := by
  induction xs generalizing position count first with
  | nil => rfl
  | cons bit rest ih =>
      simp only [scanOneHotList, List.length_cons]
      rw [ih]
      ring


theorem scanOneHotList_count (N : Nat) (xs : List Bool) (position count : Nat)
    (first : Option Nat) :
    (scanOneHotList N xs position count first).1.1 =
      count + boolTrueCount xs := by
  induction xs generalizing position count first with
  | nil => rfl
  | cons bit rest ih =>
      cases bit <;> simp [scanOneHotList, boolTrueCount, ih] <;> omega
theorem zip_nodup_of_left {α β : Type} :
    ∀ (xs : List α) (ys : List β), xs.Nodup → (xs.zip ys).Nodup
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: xs, y :: ys, h => by
      have hcons := List.nodup_cons.mp h
      have hnot : (x, y) ∉ xs.zip ys := by
        intro hm
        exact hcons.1 (List.of_mem_zip hm).1
      have htail := zip_nodup_of_left xs ys hcons.2
      simpa [List.zip] using List.nodup_cons.mpr ⟨hnot, htail⟩

theorem decodeBitIndices_nodup {N : ℕ} (bits : BitWord) :
    (decodeBitIndices (n := N) bits).Nodup := by
  unfold decodeBitIndices
  refine (zip_nodup_of_left (List.finRange N) bits.toList
    (List.nodup_finRange N)).filterMap ?_
  intro a a' i ha ha'
  rcases a with ⟨j, b⟩
  rcases a' with ⟨k, c⟩
  cases b <;> cases c <;> simp_all

theorem decodeBitIndices_toFinset_eq {N : ℕ} (bits : BitWord) :
    (decodeBitIndices (n := N) bits).toFinset =
      decodeFinsetBits (n := N) bits := by
  ext i
  rw [List.mem_toFinset,
    mem_decodeBitIndices_iff_decodeFinsetBits (n := N) bits i]



theorem filterMap_zip_trueCount {α : Type} (xs : List α) (bits : List Bool)
    (hLength : xs.length = bits.length) :
    ((xs.zip bits).filterMap fun (x, b) => if b then some x else none).length =
      boolTrueCount bits := by
  induction xs generalizing bits with
  | nil =>
      cases bits with
      | nil => rfl
      | cons b bs => simp at hLength
  | cons x xs ih =>
      cases bits with
      | nil => simp at hLength
      | cons b bs =>
          have hTail : xs.length = bs.length := by simpa using hLength
          cases b <;> simp [boolTrueCount, hTail, ih]

theorem decodeBitIndices_length_eq_trueCount {N : ℕ} (bits : BitWord)
    (hWidth : bits.size = N) :
    (decodeBitIndices (n := N) bits).length = boolTrueCount bits.toList := by
  unfold decodeBitIndices
  exact filterMap_zip_trueCount (List.finRange N) bits.toList
    (by simp [hWidth])

theorem scanOneHotList_count_eq_decodeBitIndices_length {N : ℕ}
    (bits : BitWord) (hWidth : bits.size = N) :
    (scanOneHotList N bits.toList 0 0 none).1.1 =
      (decodeBitIndices (n := N) bits).length := by
  rw [scanOneHotList_count, decodeBitIndices_length_eq_trueCount bits hWidth]
  simp




theorem scanOneHotList_count_eq_decodeFinsetCard {N : ℕ} (bits : BitWord)
    (hWidth : bits.size = N) :
    (scanOneHotList N bits.toList 0 0 none).1.1 =
      (decodeFinsetBits (n := N) bits).card := by
  rw [scanOneHotList_count_eq_decodeBitIndices_length bits hWidth]
  rw [← List.toFinset_card_of_nodup (decodeBitIndices_nodup (N := N) bits)]
  rw [decodeBitIndices_toFinset_eq]







theorem decodeFinBitsListTrace_fst {N : ℕ} (bits : BitWord) :
    (decodeFinBitsListTrace (N := N) bits).1 = decodeFinBitsList bits := by
  by_cases h : bits.size = N <;> simp [decodeFinBitsListTrace, decodeFinBitsList, h]

theorem decodeFinBitsListTrace_cost_le {N : ℕ} (bits : BitWord) :
    (decodeFinBitsListTrace (N := N) bits).2 ≤
      (3 * N + 13) * bits.size + 2 := by
  by_cases h : bits.size = N
  · simp only [decodeFinBitsListTrace, h]
    rw [scanOneHotList_cost N]
    simp [Array.length_toList, h]
    ring_nf
    omega
  · simp [decodeFinBitsListTrace, h]









theorem list_head_of_toFinset_singleton {α : Type} [DecidableEq α]
    (xs : List α) (i : α) (hNodup : xs.Nodup)
    (hSet : xs.toFinset = {i}) : xs.head? = some i := by
  have hLength : xs.length = 1 := by
    calc
      xs.length = xs.toFinset.card :=
        (List.toFinset_card_of_nodup hNodup).symm
      _ = 1 := by simp [hSet]
  cases hx : xs with
  | nil => simp [hx] at hLength
  | cons x rest =>
      cases hr : rest with
      | nil =>
          have hmem : x ∈ xs.toFinset := by simp [hx, hr]
          rw [hSet] at hmem
          have hxi : x = i := Finset.mem_singleton.mp hmem
          subst x
          rfl
      | cons y ys => simp [hx, hr] at hLength

theorem decodeFinBitsList_eq_decodeFinBits {N : ℕ} (bits : BitWord) :
    decodeFinBitsList (N := N) bits = decodeFinBits (N := N) bits := by
  by_cases hWidth : bits.size = N
  · have hcount := scanOneHotList_count_eq_decodeFinsetCard bits hWidth
    have hset := decodeBitIndices_toFinset_eq (N := N) bits
    have hNodup := decodeBitIndices_nodup (N := N) bits
    by_cases hCard : (decodeFinsetBits (n := N) bits).card = 1
    · rcases Finset.card_eq_one.mp hCard with ⟨i, hi⟩
      have hhead : (decodeBitIndices (n := N) bits).head? = some i :=
        list_head_of_toFinset_singleton _ i hNodup (by rw [hset, hi])
      have hscan :
          (scanOneHotList N bits.toList 0 0 none).1.1 = 1 := by
        rw [hcount]
        exact hCard
      have hCardFilter :
          (Finset.univ.filter (fun j : Fin N => bits.getD j.val false)).card = 1 := by
        simpa [decodeFinsetBits] using hCard
      have hFilterSingleton :
          Finset.univ.filter (fun j : Fin N => bits.getD j.val false) = {i} := by
        simpa [decodeFinsetBits] using hi

      have hneFilter :
          (Finset.univ.filter (fun j : Fin N => bits.getD j.val false)).Nonempty := by
        rw [hFilterSingleton]
        exact ⟨i, by simp⟩
      have hleft : decodeFinBitsList (N := N) bits = some i := by
        simp [decodeFinBitsList, hWidth, hscan, hhead]
      have hright : decodeFinBits (N := N) bits = some i := by
        unfold decodeFinBits
        rw [dif_pos hWidth, dif_pos hCardFilter]
        by_cases hn :
            (Finset.univ.filter (fun j : Fin N => bits.getD j.val false)).Nonempty
        · rw [dif_pos hn]
          apply congrArg some
          apply (Finset.min'_eq_iff
            (Finset.univ.filter (fun j : Fin N => bits.getD j.val false))
            hneFilter i).2
          constructor
          · rw [hFilterSingleton]
            simp
          · intro b hb
            rw [hFilterSingleton] at hb
            have hbi : b = i := Finset.mem_singleton.mp hb
            simpa [hbi]
        · exact (hn hneFilter).elim
      rw [hleft, hright]
    · have hscan :
          (scanOneHotList N bits.toList 0 0 none).1.1 ≠ 1 := by
        rw [hcount]
        exact hCard
      have hCardFilter :
          (Finset.univ.filter (fun j : Fin N => bits.getD j.val false)).card ≠ 1 := by
        simpa [decodeFinsetBits] using hCard
      have hleft : decodeFinBitsList (N := N) bits = none := by
        simp [decodeFinBitsList, hWidth, hscan]
      have hright : decodeFinBits (N := N) bits = none := by
        unfold decodeFinBits
        rw [dif_pos hWidth, dif_neg hCardFilter]
      rw [hleft, hright]
  · simp [decodeFinBitsList, decodeFinBits, hWidth]


















end FbddLow






@[expose] public section

namespace FbddLow

private theorem exactCandidates_iff_zeroFiltered {n : ℕ}
    (A : SparseBDD.Support n) (δ : ℕ) (U : Finset (Fin n)) :
    (degreeCandidates (lowPart A δ) δ U).Nonempty ↔
      ((zeroFilterSupport A (Finset.univ \ U)).filter
        (fun T => T.card = δ)).Nonempty := by
  constructor
  · rintro ⟨T, hT⟩
    rcases Finset.mem_filter.mp hT with ⟨hLow, ⟨hdegree, hsub⟩⟩
    rcases Finset.mem_filter.mp hLow with ⟨hA, hbound⟩
    have havoid : ∀ i ∈ Finset.univ \ U, i ∉ T := by
      intro i hiZU hiT
      exact (Finset.mem_sdiff.mp hiZU).2 (hsub hiT)
    refine ⟨T, Finset.mem_filter.mpr ⟨?_, hdegree⟩⟩
    exact Finset.mem_filter.mpr ⟨hA, havoid⟩
  · rintro ⟨T, hT⟩
    rcases Finset.mem_filter.mp hT with ⟨hZ, hdegree⟩
    rcases Finset.mem_filter.mp hZ with ⟨hA, havoid⟩
    have hsub : T ⊆ U := by
      intro i hiT
      by_contra hiU
      have hiZU : i ∈ Finset.univ \ U :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiU⟩
      exact havoid i hiZU hiT
    have hLow : T ∈ lowPart A δ :=
      Finset.mem_filter.mpr ⟨hA, hdegree ▸ le_rfl⟩
    exact ⟨T, Finset.mem_filter.mpr ⟨hLow, ⟨hdegree, hsub⟩⟩⟩

theorem uDegreeResidue_nonzero_implies_exact_support {n : ℕ}
    (A : SparseBDD.Support n) (δ p : ℕ) (r : ZMod p)
    (h : uDegreeResidue A p δ r ≠ 0) :
    (A.filter (fun T => T.card = δ)).Nonempty := by
  by_contra hne
  have hempty : A.filter (fun T => T.card = δ) = ∅ := by
    by_contra hnot
    exact hne (Finset.nonempty_iff_ne_empty.mpr hnot)
  apply h
  unfold uDegreeResidue
  apply Finset.sum_eq_zero
  intro T hT
  by_cases hdegree : T.card = δ
  · have hmem : T ∈ A.filter (fun T => T.card = δ) :=
      Finset.mem_filter.mpr ⟨hT, hdegree⟩
    rw [hempty] at hmem
    simp at hmem
  · simp [layerWeight, hdegree]

/-- The degree-δ support query used by zero-only self-reduction is exactly
answerable by searching bounded moduli and the δ-degree residue slots of the
restricted DAG tables. This checks one exact degree layer, never a truncated
sum that could mix in smaller terms. -/
theorem zeroOnly_candidate_iff_bounded_exact_slot {n s m : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (δ S : ℕ) (U : Finset (Fin n))
    (hcard : (lowPart (SparseBDD.diff D G) δ).card ≤ S) :
    (degreeCandidates (lowPart (SparseBDD.diff D G) δ) δ U).Nonempty ↔
      ∃ p : ℕ, 1 ≤ p ∧ p ≤ SparseBDD.cap n S ∧
        ∃ r : ZMod p,
          uDiffDegreeSlotsRestricted D G (Finset.univ \ U) δ p r ≠ 0 := by
  have hCandidates := exactCandidates_iff_zeroFiltered
    (SparseBDD.diff D G) δ U
  constructor
  · intro hc
    have hexact := hCandidates.mp hc
    have hexactRestricted :
        ((zeroRestrictedDiff D G (Finset.univ \ U)).filter
          (fun T => T.card = δ)).Nonempty := by
      rw [zeroRestrictedDiff_eq_zeroFilter]
      exact hexact
    have hlow : (lowPart (zeroRestrictedDiff D G (Finset.univ \ U)) δ).Nonempty := by
      obtain ⟨T, hT⟩ := hexactRestricted
      rcases Finset.mem_filter.mp hT with ⟨hT, hdegree⟩
      exact ⟨T, Finset.mem_filter.mpr ⟨hT, hdegree ▸ le_rfl⟩⟩
    have hbound :
        (lowPart (zeroRestrictedDiff D G (Finset.univ \ U)) δ).card ≤ S :=
      (zeroRestrictedDiff_lowPart_card_le D G (Finset.univ \ U) δ).trans hcard
    obtain ⟨p, hpLo, hpHi, hinj⟩ :=
      separateSupportFromPublic
        (lowPart (zeroRestrictedDiff D G (Finset.univ \ U)) δ) S hbound
    obtain ⟨r, hr⟩ := uDegreeResidue_nonzero_of_injective
      (zeroRestrictedDiff D G (Finset.univ \ U)) δ p hexactRestricted hinj
    exact ⟨p, hpLo, hpHi, r, by
      rw [uDiffDegreeSlotsRestricted_eq_uDegreeResidue]
      exact hr⟩
  · rintro ⟨p, hpLo, hpHi, r, hr⟩
    have hdegree :
        uDegreeResidue (zeroRestrictedDiff D G (Finset.univ \ U)) p δ r ≠ 0 := by
      rw [← uDiffDegreeSlotsRestricted_eq_uDegreeResidue]
      exact hr
    have hexactRestricted := uDegreeResidue_nonzero_implies_exact_support
      (zeroRestrictedDiff D G (Finset.univ \ U)) δ p r hdegree
    rw [zeroRestrictedDiff_eq_zeroFilter] at hexactRestricted
    exact hCandidates.mpr hexactRestricted




end FbddLow





@[expose] public section

namespace FbddLow.BinaryStorage

open FbddLow.BinaryOps



theorem powTwoOneHotTrace_eq (p : List Bool) (i : ℕ) :
    powTwoOneHotTrace p (oneHotIndex i) = powTwoBitsTrace p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      have hi : oneHotIndex (i + 1) = false :: oneHotIndex i := by
        simp [oneHotIndex, List.replicate_succ]
      simp [hi, powTwoOneHotTrace, powTwoBitsTrace, ih]



theorem shiftOneHotTrace_eq (p r : List Bool) (i : ℕ) :
    shiftOneHotTrace p r (oneHotIndex i) = shiftBitsTrace p r i := by
  simp [shiftOneHotTrace, shiftBitsTrace, powTwoOneHotTrace_eq]







theorem cellBitTrace_correct {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) (prev : MemoLayer)
    (j : Fin s) (k : Fin (d + 1)) (r : Fin p) :
    (cellBitTrace (nodeBits (D.op j)) (zeroBits Z) (tableBits prev)
      (oneHotIndex k.val) (oneHotIndex r.val) p.bits r.val.bits).1 =
        fieldToBit (memoNextLayerNatCellTrace D Z prev j k r).1 := by
  rw [memoNextLayerNatCellTrace_body]
  cases hop : D.op j with
  | out b =>
      simp only [nodeBits, cellBitTrace, oneHotIndex_head]
      cases b <;> by_cases hk : k.val = 0 <;> by_cases hr : r.val = 0 <;>
        simp [fieldToBit, hk, hr]
  | test i l u =>
      simp only [nodeBits, cellBitTrace, zeroBits_read, oneHotIndex_head]
      by_cases hz : i ∈ Z
      · simp [hz, getMemoBitTrace_correct]
      · by_cases hk : k.val = 0
        · have hbase := getMemoBitTrace_correct prev l k r
          simp only [hk] at hbase
          simp [hz, hk, hbase]
        · have hdegree : (oneHotIndex k.val).tail = oneHotIndex (k.val - 1) := by
            cases hkv : k.val with
            | zero => exact (hk hkv).elim
            | succ q => simpa [hkv] using oneHotIndex_tail_succ q
          have hshift :
              value (shiftOneHotTrace p.bits r.val.bits (oneHotIndex i.val)).1 =
                (memoShiftNat p i.val r).val := by
            rw [shiftOneHotTrace_eq]
            exact memoShiftBitTrace_value i.val r
          let kd : Fin (d + 1) := ⟨k.val - 1, by omega⟩
          let rr : Fin p := memoShiftNat p i.val r
          have hleft := getMemoBitTrace_correct prev l kd rr
          have hright := getMemoBitTrace_correct prev u kd rr
          change (getMemoBitTrace (tableBits prev) (oneHotIndex l.val)
            (oneHotIndex (k.val - 1)) (oneHotIndex (memoShiftNat p i.val r).val)).1 =
              fieldToBit (memoGetNat prev l kd rr) at hleft
          change (getMemoBitTrace (tableBits prev) (oneHotIndex u.val)
            (oneHotIndex (k.val - 1)) (oneHotIndex (memoShiftNat p i.val r).val)).1 =
              fieldToBit (memoGetNat prev u kd rr) at hright
          simp [hz, hk, hdegree, bitsToIndexTrace_value, hshift,
            getMemoBitTrace_correct, fieldToBit_add, hleft, hright, kd, rr]



theorem bitsLength_le_value (x : ℕ) : x.bits.length ≤ x := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.2 x.lt_two_pow_self

theorem cellBitTrace_cost_le {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) (prev : MemoLayer)
    (j : Fin s) (k : Fin (d + 1)) (r : Fin p) :
    (cellBitTrace (nodeBits (D.op j)) (zeroBits Z) (tableBits prev)
      (oneHotIndex k.val) (oneHotIndex r.val) p.bits r.val.bits).2 ≤
        cellBitCostBound n s d p := by
  let bound := n + s + d + p + 10
  have hk : (oneHotIndex k.val).length ≤ bound := by
    simp only [oneHotIndex_length]
    dsimp [bound]
    have h := k.isLt
    omega
  have hr : (oneHotIndex r.val).length ≤ bound := by
    simp only [oneHotIndex_length]
    dsimp [bound]
    have h := r.isLt
    omega
  have hkTail : (oneHotIndex k.val).tail.length ≤ bound := by
    have htail (xs : List Bool) : xs.tail.length ≤ xs.length := by
      cases xs <;> simp
    exact le_trans (htail _) hk
  have hsize : p.bits.length ≤ p := bitsLength_le_value p
  have hrsize : r.val.bits.length ≤ p :=
    le_trans (bitsLength_le_value r.val) (Nat.le_of_lt r.isLt)
  have memoBound (a b c : List Bool) (ha : a.length ≤ bound)
      (hb : b.length ≤ bound) (hc : c.length ≤ bound) :
      (getMemoBitTrace (tableBits prev) a b c).2 ≤ 6 * bound + 9 := by
    have h := getMemoBitTrace_cost_le (tableBits prev) a b c
    omega
  cases D.op j with
  | out b =>
      simp [nodeBits, cellBitTrace, cellBitCostBound]
  | test i l v =>
      let shift := shiftOneHotTrace p.bits r.val.bits (oneHotIndex i.val)
      let index := bitsToIndexTrace shift.1
      have hi : i.val ≤ n := Nat.le_of_lt i.isLt
      have hl : (oneHotIndex l.val).length ≤ bound := by
        simp only [oneHotIndex_length]
        dsimp [bound]
        have h := l.isLt
        omega
      have hv : (oneHotIndex v.val).length ≤ bound := by
        simp only [oneHotIndex_length]
        dsimp [bound]
        have h := v.isLt
        omega
      have hvar : (oneHotIndex i.val).length ≤ bound := by
        simp only [oneHotIndex_length]
        dsimp [bound]
        omega
      have hzero := readTrace_cost_le (zeroBits Z) (oneHotIndex i.val)
      have hzero' :
          (readTrace (zeroBits Z) (oneHotIndex i.val)).2 ≤ 2 * (bound + 1) := by
        omega
      have hbase := memoBound (oneHotIndex l.val) (oneHotIndex k.val)
        (oneHotIndex r.val) hl hk hr
      have hshiftLen :
          shift.1.length ≤ 2 * p + n + 4 := by
        have h := shiftBitsTrace_length_le p.bits r.val.bits i.val
        dsimp only [shift]
        rw [shiftOneHotTrace_eq]
        omega
      have hshiftValue : value shift.1 < p := by
        dsimp only [shift]
        rw [shiftOneHotTrace_eq]
        have h := memoShiftBitTrace_value i.val r
        change value (shiftBitsTrace p.bits r.val.bits i.val).1 =
          (memoShiftNat p i.val r).val at h
        rw [h]
        exact (memoShiftNat p i.val r).isLt
      have hindexLen : index.1.length ≤ bound := by
        dsimp only [index]
        rw [bitsToIndexTrace_value, oneHotIndex_length]
        dsimp [bound]
        omega
      have hindexCost : index.2 ≤ 4 * (2 * p + n + 5) * (p + 1) := by
        have h := bitsToIndexTrace_cost_le shift.1
        have hmul : 4 * (shift.1.length + 1) * (value shift.1 + 1) ≤
            4 * (2 * p + n + 5) * (p + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
        dsimp only [index]
        omega
      have hlcost := memoBound (oneHotIndex l.val) (oneHotIndex k.val).tail index.1
        hl hkTail hindexLen
      have hvcost := memoBound (oneHotIndex v.val) (oneHotIndex k.val).tail index.1
        hv hkTail hindexLen
      have hfactor :
          (i.val + 1) * (40 * (p.bits.length + i.val) + 50) ≤
            (n + 1) * (40 * (p + n) + 50) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hshiftCost : shift.2 ≤
          (n + 1) * (40 * (p + n) + 50) + 48 * (2 * p + n + 4) + 8 := by
        have h := shiftBitsTrace_cost_le p.bits r.val.bits i.val
        dsimp only [shift]
        rw [shiftOneHotTrace_eq]
        omega
      dsimp only [nodeBits, cellBitTrace]
      split
      · dsimp [cellBitCostBound, bound] at *
        omega
      · split
        · dsimp [cellBitCostBound, bound] at *
          omega
        · dsimp [cellBitCostBound, bound, shift, index] at *
          omega








end FbddLow.BinaryStorage




@[expose] public section

namespace FbddLow



theorem rawArrayLookupTrace_value {α : Type} [Inhabited α] (xs : Array α) (i : ℕ) :
    (rawArrayLookupTrace xs i).1 = xs.getD i default := by
  simp only [rawArrayLookupTrace, BinaryStorage.oneHotIndexTrace_value,
    BinaryStorage.oneHotIndex]
  exact BinaryStorage.readTrace_array xs i []

theorem rawArrayLookupTrace_cost_le {α : Type} [Inhabited α] (xs : Array α) (i : ℕ) :
    (rawArrayLookupTrace xs i).2 ≤ xs.size + 3 * i + 6 := by
  have h := BinaryStorage.readTrace_cost_le xs.toList (BinaryStorage.oneHotIndex i)
  simp only [BinaryStorage.oneHotIndex_length] at h
  simp only [rawArrayLookupTrace, BinaryStorage.oneHotIndexTrace_value,
    BinaryStorage.oneHotIndexTrace_cost]
  omega




end FbddLow




@[expose] public section

namespace FbddLow





theorem decodeNodeBitsListTrace_fst {n s : ℕ} (b : NodeBits n s) :
    (decodeNodeBitsListTrace b).1 = decodeNodeBits b := by
  by_cases hw : b.varBits.size = n ∧ b.low.size = s ∧ b.high.size = s
  · by_cases ht : b.isTest
    · simp [decodeNodeBitsListTrace, decodeNodeBits, hw, ht,
        decodeFinBitsListTrace_fst, decodeFinBitsList_eq_decodeFinBits]
    · simp [decodeNodeBitsListTrace, decodeNodeBits, hw, ht]
  · simp [decodeNodeBitsListTrace, decodeNodeBits, hw]

theorem decodeNodeBitsListTrace_cost_le {n s : ℕ} (b : NodeBits n s) :
    (decodeNodeBitsListTrace b).2 ≤ bitNodeDecodeCost n s := by
  by_cases hw : b.varBits.size = n ∧ b.low.size = s ∧ b.high.size = s
  · by_cases ht : b.isTest
    · have hv := decodeFinBitsListTrace_cost_le (N := n) b.varBits
      have hl := decodeFinBitsListTrace_cost_le (N := s) b.low
      have hr := decodeFinBitsListTrace_cost_le (N := s) b.high
      rw [hw.1] at hv
      rw [hw.2.1] at hl
      rw [hw.2.2] at hr
      simp [decodeNodeBitsListTrace, hw, ht]
      unfold bitNodeDecodeCost
      omega
    · simp [decodeNodeBitsListTrace, hw, ht, bitNodeDecodeCost]
      omega
  · simp [decodeNodeBitsListTrace, hw, bitNodeDecodeCost]
    omega



theorem decodeNodeListBitTrace_fst {n s : ℕ} (xs : List (NodeBits n s)) :
    (decodeNodeListBitTrace xs).1 = decodeNodeList xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      simp [decodeNodeListBitTrace, decodeNodeList, decodeNodeBitsListTrace_fst, ih]

theorem decodeNodeListBitTrace_cost_le {n s : ℕ} (xs : List (NodeBits n s)) :
    (decodeNodeListBitTrace xs).2 ≤ xs.length * (bitNodeDecodeCost n s + 1) + 1 := by
  induction xs with
  | nil => simp [decodeNodeListBitTrace]
  | cons b bs ih =>
      have hb := decodeNodeBitsListTrace_cost_le b
      simp only [decodeNodeListBitTrace, List.length_cons, Nat.succ_mul]
      omega



theorem decodeNodeArrayBitTrace_fst {n s : ℕ} (xs : Array (NodeBits n s)) :
    (decodeNodeArrayBitTrace xs).1 = decodeNodeArray xs := by
  simp [decodeNodeArrayBitTrace, decodeNodeArray, decodeNodeListBitTrace_fst]

theorem decodeNodeArrayBitTrace_cost_le {n s : ℕ} (xs : Array (NodeBits n s)) :
    (decodeNodeArrayBitTrace xs).2 ≤ xs.size * (bitNodeDecodeCost n s + 3) + 1 := by
  have hrun := decodeNodeListBitTrace_cost_le xs.toList
  have hsize : xs.toList.length = xs.size := by simp
  have hout : ((decodeNodeListBitTrace xs.toList).1.map List.length).getD 0 ≤ xs.size := by
    cases hresult : (decodeNodeListBitTrace xs.toList).1 with
    | none => simp
    | some ops =>
        have hdecoded : decodeNodeList xs.toList = some ops := by
          rw [← decodeNodeListBitTrace_fst]
          exact hresult
        simp [decodeNodeList_success_length _ _ hdecoded, hsize]
  rw [hsize] at hrun
  simp only [decodeNodeArrayBitTrace]
  nlinarith






end FbddLow







@[expose] public section

namespace FbddLow









/-- The table cell equals the proven recursive slot. -/
theorem memoPairCell_correct {n s m d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (Z : Finset (Fin n)) (T : MemoLayer × MemoLayer)
    (hD : T.1 = memoLayersNat (d := d) (p := p) D Z s)
    (hG : T.2 = memoLayersNat (d := d) (p := p) G Z m)
    (δ : Fin (d + 1)) (r : Fin p) :
    memoPairCell D G T δ r =
      uDiffDegreeSlotsRestricted D G Z δ.val p (r.val : ZMod p) := by
  unfold memoPairCell
  rw [hD, hG]
  simp [uDiffDegreeSlotsRestricted,
    memoLayersNat_correct (p := p) D Z s D.root δ r,
    memoLayersNat_correct (p := p) G Z m G.root δ r]

/-- Searching all residues in an array-backed table is equivalent to a
nonzero exact-degree recursive slot. -/
theorem memoExactAt_correct {n s m d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (Z : Finset (Fin n)) (T : MemoLayer × MemoLayer)
    (hD : T.1 = memoLayersNat (d := d) (p := p) D Z s)
    (hG : T.2 = memoLayersNat (d := d) (p := p) G Z m)
    (δ : Fin (d + 1)) :
    memoExactAt (p := p) D G T δ = true ↔
      ∃ r : ZMod p, uDiffDegreeSlotsRestricted D G Z δ.val p r ≠ 0 := by
  unfold memoExactAt
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq⟩
    have hcell := (Finset.mem_filter.mp hq).2
    have hneq : memoPairCell D G T δ q ≠ 0 :=
      of_decide_eq_true hcell
    refine ⟨(q.val : ZMod p), ?_⟩
    rw [← memoPairCell_correct D G Z T hD hG δ q]
    exact hneq
  · rintro ⟨r, hr⟩
    let q : Fin p := ⟨r.val, ZMod.val_lt r⟩
    have hcast : (q.val : ZMod p) = r := ZMod.natCast_zmod_val r
    have hneq : memoPairCell D G T δ q ≠ 0 := by
      rw [memoPairCell_correct D G Z T hD hG δ q, hcast]
      exact hr
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact decide_eq_true hneq



theorem memoScanDegreesAtModulus_mem_iff {n s m d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (Z : Finset (Fin n)) (δ : ℕ) :
    δ ∈ memoScanDegreesAtModulus (d := d) (p := p) D G Z ↔
      δ ≤ d ∧ ∃ r : ZMod p,
        uDiffDegreeSlotsRestricted D G Z δ p r ≠ 0 := by
  unfold memoScanDegreesAtModulus
  simp only [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hδrange, hquery⟩
    have hδ : δ ≤ d := by omega
    have hcorrect :
        memoExactAt (p := p) D G (memoPairTables D G Z d p)
          ⟨δ, hδrange⟩ = true ↔
          ∃ r : ZMod p, uDiffDegreeSlotsRestricted D G Z δ p r ≠ 0 :=
      memoExactAt_correct D G Z (memoPairTables D G Z d p) rfl rfl
        ⟨δ, hδrange⟩
    exact ⟨hδ, hcorrect.mp (by simpa [hδ] using hquery)⟩
  · rintro ⟨hδ, hr⟩
    have hδrange : δ < d + 1 := Nat.lt_succ_of_le hδ
    have hcorrect :
        memoExactAt (p := p) D G (memoPairTables D G Z d p)
          ⟨δ, hδrange⟩ = true ↔
          ∃ r : ZMod p, uDiffDegreeSlotsRestricted D G Z δ p r ≠ 0 :=
      memoExactAt_correct D G Z (memoPairTables D G Z d p) rfl rfl
        ⟨δ, hδrange⟩
    refine ⟨by omega, ?_⟩
    simpa [hδ] using hcorrect.mpr hr



theorem memoEnumerateBounded_mem_iff {n s m d cap : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (Z : Finset (Fin n)) (p δ : ℕ) :
    (p, δ) ∈ memoEnumerateBounded (d := d) (cap := cap) D G Z ↔
      1 ≤ p ∧ p ≤ cap ∧ δ ≤ d ∧
        ∃ r : ZMod p,
          uDiffDegreeSlotsRestricted D G Z δ p r ≠ 0 := by
  unfold memoEnumerateBounded
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, δ', hδ', hp, hdegree⟩
    have hpEq : p = q + 1 := by omega
    subst p
    have hdelta : δ' = δ := by omega
    subst δ'
    have hscan := (memoScanDegreesAtModulus_mem_iff (d := d) (p := q + 1) D G Z δ).mp hδ'
    exact ⟨by omega, by omega, hscan.1, hscan.2⟩
  · rintro ⟨hpLo, hpHi, hδ, hr⟩
    letI : NeZero p := ⟨by omega⟩
    have hpeq : p - 1 + 1 = p := by omega
    have hr' := hr
    rw [← hpeq] at hr'
    refine ⟨p - 1, ?_, δ, ?_, ?_, ?_⟩
    · omega
    · have hscan :
        δ ∈ memoScanDegreesAtModulus (d := d) (p := p - 1 + 1) D G Z :=
          (memoScanDegreesAtModulus_mem_iff (d := d) (p := p - 1 + 1)
            D G Z δ).mpr ⟨hδ, hr'⟩
      simpa [hpeq] using hscan
    · omega
    · simp [hpeq]

/-- The full p=1..cap array enumeration answers the same zero-only
candidate query as the abstract exact-degree oracle. -/
theorem memoEnumeratedDegree_iff_candidate {n s m : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (d S δ : ℕ) (U : Finset (Fin n))
    (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S) :
    (∃ p, (p, δ) ∈
        memoEnumerateBounded (d := d) (cap := SparseBDD.cap n S)
          D G (Finset.univ \ U)) ↔
      (degreeCandidates (lowPart (SparseBDD.diff D G) d) δ U).Nonempty := by
  constructor
  · rintro ⟨p, hmem⟩
    have hslot := (memoEnumerateBounded_mem_iff
      (d := d) (cap := SparseBDD.cap n S) D G
      (Finset.univ \ U) p δ).mp hmem
    have hδ : δ ≤ d := hslot.2.2.1
    have hcardδ :
        (lowPart (SparseBDD.diff D G) δ).card ≤ S := by
      apply (Finset.card_le_card ?_).trans hcard
      intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTd, hdegree⟩
      exact Finset.mem_filter.mpr ⟨hTd, hdegree.trans hδ⟩
    obtain ⟨T, hT⟩ :=
      (zeroOnly_candidate_iff_bounded_exact_slot D G δ S U hcardδ).mpr
        ⟨p, hslot.1, hslot.2.1, hslot.2.2.2⟩
    rcases Finset.mem_filter.mp hT with ⟨hLowδ, hdegree, hsub⟩
    have hDiff := (Finset.mem_filter.mp hLowδ).1
    refine ⟨T, Finset.mem_filter.mpr ⟨?_, hdegree, hsub⟩⟩
    exact Finset.mem_filter.mpr ⟨hDiff, hdegree ▸ hslot.2.2.1⟩
  · intro hc
    obtain ⟨T, hT⟩ := hc
    rcases Finset.mem_filter.mp hT with ⟨hLowd, hdegree, hsub⟩
    have hDiff := (Finset.mem_filter.mp hLowd).1
    have hbound := (Finset.mem_filter.mp hLowd).2
    have hδ : δ ≤ d := hdegree ▸ hbound
    have hLowδ : T ∈ lowPart (SparseBDD.diff D G) δ :=
      Finset.mem_filter.mpr ⟨hDiff, hdegree ▸ le_rfl⟩
    have hcδ : (degreeCandidates (lowPart (SparseBDD.diff D G) δ) δ U).Nonempty :=
      ⟨T, Finset.mem_filter.mpr ⟨hLowδ, hdegree, hsub⟩⟩
    have hcardδ :
        (lowPart (SparseBDD.diff D G) δ).card ≤ S := by
      apply (Finset.card_le_card ?_).trans hcard
      intro R hR
      rcases Finset.mem_filter.mp hR with ⟨hRd, hRdegree⟩
      exact Finset.mem_filter.mpr ⟨hRd, hRdegree.trans hδ⟩
    obtain ⟨p, hpLo, hpHi, r, hr⟩ :=
      (zeroOnly_candidate_iff_bounded_exact_slot D G δ S U hcardδ).mp hcδ
    have hmem :=
      (memoEnumerateBounded_mem_iff
        (d := d) (cap := SparseBDD.cap n S) D G
        (Finset.univ \ U) p δ).mpr
        ⟨hpLo, hpHi, hδ, ⟨r, hr⟩⟩
    exact ⟨p, hmem⟩



/-- A selected degree is a real exact-support layer and is the least such
degree up to the promised cutoff. -/
theorem memoLeastDegree_spec {n s m : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (d S δ : ℕ)
    (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S)
    (hselect : memoLeastDegree (d := d) (S := S) D G = some δ) :
    (degreeCandidates (lowPart (SparseBDD.diff D G) d) δ
      Finset.univ).Nonempty ∧
      ∀ δ', (degreeCandidates (lowPart (SparseBDD.diff D G) d) δ'
        Finset.univ).Nonempty → δ ≤ δ' := by
  unfold memoLeastDegree at hselect
  have hmin := (List.min?_eq_some_iff.mp hselect)
  constructor
  · obtain ⟨pair, hmem, hdegree⟩ := List.mem_map.mp hmin.1
    rcases pair with ⟨p, δ'⟩
    have hδ' : δ' = δ := by simpa using hdegree
    subst δ'
    have hpair := memoEnumeratedDegree_iff_candidate
      D G d S δ Finset.univ hcard
    exact hpair.mp ⟨p, by simpa using hmem⟩
  · intro δ' hc
    obtain ⟨p, hpair⟩ :=
      (memoEnumeratedDegree_iff_candidate
        D G d S δ' Finset.univ hcard).mpr hc
    have hpair' : (p, δ') ∈
        memoEnumerateBounded (d := d) (cap := SparseBDD.cap n S)
          D G ∅ := by
      simpa using hpair
    have hmem : δ' ∈
        (memoEnumerateBounded (d := d) (cap := SparseBDD.cap n S)
          D G ∅).map Prod.snd :=
      List.mem_map.mpr ⟨(p, δ'), hpair', rfl⟩
    exact hmin.2 δ' hmem

/-- Under the low-part sparsity promise, the finite scan finds a degree
exactly when the low-degree difference has some support term. -/
theorem memoLeastDegree_isSome_iff {n s m : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (d S : ℕ)
    (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S) :
    (∃ δ, memoLeastDegree (d := d) (S := S) D G = some δ) ↔
      (lowPart (SparseBDD.diff D G) d).Nonempty := by
  constructor
  · rintro ⟨δ, hselect⟩
    obtain ⟨T, hT⟩ :=
      (memoLeastDegree_spec D G d S δ hcard hselect).1
    exact ⟨T, (Finset.mem_filter.mp hT).1⟩
  · intro hlow
    obtain ⟨T₀, hT₀⟩ := hlow
    have hbound := (Finset.mem_filter.mp hT₀).2
    have hc₀ :
        (degreeCandidates (lowPart (SparseBDD.diff D G) d) T₀.card
          Finset.univ).Nonempty :=
      ⟨T₀, Finset.mem_filter.mpr
        ⟨hT₀, rfl, Finset.subset_univ _⟩⟩
    obtain ⟨p, hp⟩ :=
      (memoEnumeratedDegree_iff_candidate
        D G d S T₀.card Finset.univ hcard).mpr hc₀
    have hp' : (p, T₀.card) ∈
        memoEnumerateBounded (d := d) (cap := SparseBDD.cap n S)
          D G ∅ := by
      simpa using hp
    have hmem : T₀.card ∈
        (memoEnumerateBounded (d := d) (cap := SparseBDD.cap n S)
          D G ∅).map Prod.snd :=
      List.mem_map.mpr ⟨(p, T₀.card), hp', rfl⟩
    cases hselect : memoLeastDegree (d := d) (S := S) D G with
    | none =>
        have hnil :
            (memoEnumerateBounded (d := d) (cap := SparseBDD.cap n S)
              D G ∅).map Prod.snd = [] := by
          apply List.min?_eq_none_iff.mp
          simpa [memoLeastDegree] using hselect
        simp [hnil] at hmem
    | some δ => exact ⟨δ, by simpa [memoLeastDegree] using hselect⟩



theorem memoDegreeHit_iff_candidate {n s m : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (d S δ : ℕ) (U : Finset (Fin n))
    (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S) :
    memoDegreeHit (d := d) (S := S) D G (Finset.univ \ U) δ = true ↔
      (degreeCandidates (lowPart (SparseBDD.diff D G) d) δ U).Nonempty := by
  unfold memoDegreeHit
  rw [List.any_eq_true]
  constructor
  · rintro ⟨pair, hmem, hdegree⟩
    rcases pair with ⟨p, δ'⟩
    have hdegree' : δ' = δ := of_decide_eq_true hdegree
    have hmem' : (p, δ) ∈
        memoEnumerateBounded (d := d) (cap := SparseBDD.cap n S)
          D G (Finset.univ \ U) := by
      simpa [hdegree'] using hmem
    exact (memoEnumeratedDegree_iff_candidate D G d S δ U hcard).mp
      ⟨p, hmem'⟩
  · intro hc
    obtain ⟨p, hmem⟩ :=
      (memoEnumeratedDegree_iff_candidate D G d S δ U hcard).mpr hc
    exact ⟨(p, δ), hmem, decide_eq_true rfl⟩



theorem memoZeroStepState_eq_zeroStepState {n s m : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (d S δ : ℕ) (U R : Finset (Fin n)) (i : Fin n)
    (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S) :
    memoZeroStepState (d := d) (S := S) D G δ U R i =
      zeroStepState (lowPart (SparseBDD.diff D G) d) δ U R i := by
  have hquery := memoDegreeHit_iff_candidate D G d S δ (U.erase i) hcard
  simp [memoZeroStepState, zeroStepState, hquery]



/-- The real array-backed run coincides state-by-state with the proved
zero-only semantic self-reduction under the low-degree sparsity promise. -/
theorem memoZeroRunState_eq_zeroRunState {n s m : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (d S δ : ℕ) (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S)
    (vars : List (Fin n)) (q : Finset (Fin n) × Finset (Fin n)) :
    memoZeroRunState (d := d) (S := S) D G δ vars q =
      zeroRunState (lowPart (SparseBDD.diff D G) d) δ vars q := by
  induction vars generalizing q with
  | nil => rfl
  | cons i rest ih =>
      change memoZeroRunState (d := d) (S := S) D G δ rest
          (memoZeroStepState (d := d) (S := S) D G δ q.1 q.2 i) =
        zeroRunState (lowPart (SparseBDD.diff D G) d) δ rest
          (zeroStepState (lowPart (SparseBDD.diff D G) d) δ q.1 q.2 i)
      rw [memoZeroStepState_eq_zeroStepState D G d S δ q.1 q.2 i hcard]
      exact ih _



theorem memoGreedySupport_is_degree_term {n s m : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (d S δ : ℕ)
    (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S)
    (hcandidate :
      (degreeCandidates (lowPart (SparseBDD.diff D G) d) δ
        Finset.univ).Nonempty) :
    memoGreedySupport (d := d) (S := S) D G δ ∈
        lowPart (SparseBDD.diff D G) d ∧
      (memoGreedySupport (d := d) (S := S) D G δ).card = δ := by
  rw [memoGreedySupport, memoZeroRunState_eq_zeroRunState
    D G d S δ hcard]
  exact publicZeroRun_returns_term
    (lowPart (SparseBDD.diff D G) d) δ hcandidate



theorem memoAlgorithm_returns_lightest_disagreement {n s m : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (d S : ℕ)
    (hlow : (lowPart (SparseBDD.diff D G) d).Nonempty)
    (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S) :
    ∃ x : SparseBDD.X n,
      memoAlgorithm (d := d) (S := S) D G = some x ∧
      SparseBDD.eval D x ≠ SparseBDD.eval G x ∧
      weight x ≤ d ∧
      ∀ y : SparseBDD.X n,
        SparseBDD.eval D y ≠ SparseBDD.eval G y →
          weight x ≤ weight y := by
  obtain ⟨T₀, hT₀⟩ := hlow
  have hT₀bound := (Finset.mem_filter.mp hT₀).2
  have hc₀ :
      (degreeCandidates (lowPart (SparseBDD.diff D G) d) T₀.card
        Finset.univ).Nonempty :=
    ⟨T₀, Finset.mem_filter.mpr ⟨hT₀, rfl, Finset.subset_univ _⟩⟩
  have hpair :=
    (memoEnumeratedDegree_iff_candidate D G d S T₀.card
      Finset.univ hcard).mpr hc₀
  have hmem : T₀.card ∈
      (memoEnumerateBounded (d := d) (cap := SparseBDD.cap n S)
        D G ∅).map Prod.snd := by
    obtain ⟨p, hp⟩ := hpair
    have hp' : (p, T₀.card) ∈
        memoEnumerateBounded (d := d) (cap := SparseBDD.cap n S)
          D G ∅ := by
      simpa using hp
    exact List.mem_map.mpr ⟨(p, T₀.card), hp', rfl⟩
  cases hselect : memoLeastDegree (d := d) (S := S) D G with
  | none =>
      have hnil :
          (memoEnumerateBounded (d := d) (cap := SparseBDD.cap n S)
            D G ∅).map Prod.snd = [] := by
        apply List.min?_eq_none_iff.mp
        simpa [memoLeastDegree] using hselect
      simp [hnil] at hmem
  | some δ =>
      have hspec := memoLeastDegree_spec D G d S δ hcard hselect
      let T := memoGreedySupport (d := d) (S := S) D G δ
      have hterm :=
        memoGreedySupport_is_degree_term D G d S δ hcard hspec.1
      have hT : T ∈ lowPart (SparseBDD.diff D G) d := hterm.1
      have hcardT : T.card = δ := hterm.2
      have hleast : ∀ R ∈ SparseBDD.diff D G, T.card ≤ R.card := by
        intro R hR
        by_cases hRd : R.card ≤ d
        · have hcR :
              (degreeCandidates (lowPart (SparseBDD.diff D G) d)
                R.card Finset.univ).Nonempty :=
            ⟨R, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨hR, hRd⟩, rfl,
                Finset.subset_univ _⟩⟩
          have hδR := hspec.2 R.card hcR
          calc
            T.card = δ := hcardT
            _ ≤ R.card := hδR
        · have hδd : δ ≤ d := by
            have hTbound := (Finset.mem_filter.mp hT).2
            exact hcardT ▸ hTbound
          have hRlarge : d < R.card := by omega
          omega
      have hTdiff := (Finset.mem_filter.mp hT).1
      have hnonzero := minimum_support_term_indicator_eval_nonzero
        (SparseBDD.diff D G) T hTdiff hleast
      have hdis :=
        (diff_anf_eval_iff_disagreement D G (indicator T)).mp hnonzero
      refine ⟨indicator T, ?_, hdis, ?_, ?_⟩
      · simp [memoAlgorithm, hselect, T]
      · simpa [weight, ones, indicator] using
          (Finset.mem_filter.mp hT).2
      · intro y hy
        have hdiff := (diff_anf_eval_iff_disagreement D G y).mpr hy
        obtain ⟨R, hR, hsub⟩ :=
          eval_nonzero_contains_monomial (SparseBDD.diff D G) y hdiff
        calc
          weight (indicator T) = T.card := by simp [weight, ones, indicator]
          _ ≤ R.card := hleast R hR
          _ ≤ weight y := by
            simpa [weight] using Finset.card_le_card hsub





























end FbddLow





@[expose] public section

namespace FbddLow.BinaryStorage



theorem mapBitTrace_value {α β : Type} (f : α → β × ℕ) (xs : List α) :
    (mapBitTrace f xs).1 = xs.map (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mapBitTrace, ih]

theorem mapBitTrace_cost_le {α β : Type} (f : α → β × ℕ) (xs : List α)
    (B : ℕ) (h : ∀ x ∈ xs, (f x).2 ≤ B) :
    (mapBitTrace f xs).2 ≤ xs.length * (B + 1) := by
  induction xs with
  | nil => simp [mapBitTrace]
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht : ∀ y ∈ xs, (f y).2 ≤ B := by
        intro y hy
        exact h y (by simp [hy])
      have hr := ih ht
      simp only [mapBitTrace, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega



theorem gridRowTrace_value {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) (prev : MemoLayer)
    (j : Fin s) (k : Fin (d + 1)) :
    (gridRowTrace (p := p) D Z prev j k).1 =
      List.ofFn (fun r : Fin p =>
        fieldToBit (memoGetNat (memoNextLayerNat (d := d) (p := p) D Z prev) j k r)) := by
  unfold gridRowTrace
  rw [mapBitTrace_value, ← List.ofFn_eq_map]
  congr 1
  funext r
  rw [cellBitTrace_correct, memoNextLayerNatCellTrace_fst]





theorem gridPlaneTrace_value {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) (prev : MemoLayer) (j : Fin s) :
    (gridPlaneTrace (d := d) (p := p) D Z prev j).1 =
      List.ofFn (fun k : Fin (d + 1) => List.ofFn (fun r : Fin p =>
        fieldToBit (memoGetNat (memoNextLayerNat (d := d) (p := p) D Z prev) j k r))) := by
  unfold gridPlaneTrace
  rw [mapBitTrace_value, ← List.ofFn_eq_map]
  congr 1
  funext k
  exact gridRowTrace_value D Z prev j k





theorem gridLayerTrace_value {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) (prev : MemoLayer) :
    (gridLayerTrace (d := d) (p := p) D Z prev).1 =
      List.ofFn (fun j : Fin s => List.ofFn (fun k : Fin (d + 1) =>
        List.ofFn (fun r : Fin p =>
          fieldToBit (memoGetNat (memoNextLayerNat (d := d) (p := p) D Z prev) j k r)))) := by
  unfold gridLayerTrace
  rw [mapBitTrace_value, ← List.ofFn_eq_map]
  congr 1
  funext j
  exact gridPlaneTrace_value D Z prev j



theorem tableBits_ofFn {s d p : ℕ} (f : Fin s → Fin (d + 1) → Fin p → SparseBDD.F) :
    tableBits (Array.ofFn (fun j => Array.ofFn (fun k => Array.ofFn (f j k)))) =
      List.ofFn (fun j => List.ofFn (fun k => List.ofFn (fun r => fieldToBit (f j k r)))) := by
  simp only [tableBits, planeBits, rowBits, Array.toList_ofFn, List.map_ofFn,
    Function.comp_def]

theorem memoGetNat_ofFn {s d p : ℕ} (f : Fin s → Fin (d + 1) → Fin p → SparseBDD.F)
    (j : Fin s) (k : Fin (d + 1)) (r : Fin p) :
    memoGetNat (Array.ofFn (fun a => Array.ofFn (fun b => Array.ofFn (f a b)))) j k r =
      f j k r := by
  simp [memoGetNat, Array.getD_eq_getD_getElem?, j.isLt, k.isLt, r.isLt]

theorem gridLayerTrace_tableBits {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) (prev : MemoLayer) :
    (gridLayerTrace (d := d) (p := p) D Z prev).1 =
      tableBits (memoNextLayerNat (d := d) (p := p) D Z prev) := by
  rw [gridLayerTrace_value]
  unfold memoNextLayerNat
  rw [tableBits_ofFn]
  congr 1
  funext j
  congr 1
  funext k
  congr 1
  funext r
  exact congrArg fieldToBit (memoGetNat_ofFn _ j k r)









theorem rawLayerTrace_cost_le (nodes : List BitNode) (zero : List Bool)
    (prev : List (List (List Bool))) (degrees : List (List Bool))
    (p : List Bool) (residues : List ResidueWire) (B : ℕ)
    (h : ∀ node ∈ nodes, ∀ degree ∈ degrees, ∀ r ∈ residues,
      (cellBitTrace node zero prev degree r.1 p r.2).2 ≤ B) :
    (rawLayerTrace nodes zero prev degrees p residues).2 ≤
      nodes.length * (degrees.length * (residues.length * (B + 1) + 1) + 1) := by
  unfold rawLayerTrace
  apply mapBitTrace_cost_le
  intro node hn
  unfold rawPlaneTrace
  apply mapBitTrace_cost_le
  intro degree hd
  unfold rawRowTrace
  apply mapBitTrace_cost_le
  intro r hr
  exact h node hn degree hd r hr







theorem rawLayerTrace_refines {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) (prev : MemoLayer) :
    (rawLayerTrace (nodeWires D) (zeroBits Z) (tableBits prev)
      (degreeWires d) p.bits (residueWires p)).1 =
        tableBits (memoNextLayerNat (d := d) (p := p) D Z prev) := by
  rw [← gridLayerTrace_tableBits]
  simp only [rawLayerTrace, rawPlaneTrace, rawRowTrace, nodeWires, degreeWires,
    residueWires, gridLayerTrace, gridPlaneTrace, gridRowTrace, mapBitTrace_value,
    List.map_ofFn, ← List.ofFn_eq_map, Function.comp_def]

theorem rawLayerTrace_cost_specialized {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) (prev : MemoLayer) :
    (rawLayerTrace (nodeWires D) (zeroBits Z) (tableBits prev)
      (degreeWires d) p.bits (residueWires p)).2 ≤
      s * ((d + 1) * (p * (cellBitCostBound n s d p + 1) + 1) + 1) := by
  have h := rawLayerTrace_cost_le (nodeWires D) (zeroBits Z) (tableBits prev)
    (degreeWires d) p.bits (residueWires p) (cellBitCostBound n s d p) (by
      intro node hn degree hd r hr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hn
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hd
      obtain ⟨ri, rfl⟩ := List.mem_ofFn.mp hr
      exact cellBitTrace_cost_le D Z prev j k ri)
  simpa [nodeWires, degreeWires, residueWires] using h







theorem zeroLayerTrace_cost_le (nodes : List BitNode) (degrees : List (List Bool))
    (residues : List ResidueWire) :
    (zeroLayerTrace nodes degrees residues).2 ≤
      nodes.length * (degrees.length * (residues.length + 1) + 1) := by
  unfold zeroLayerTrace
  apply mapBitTrace_cost_le
  intro node hn
  unfold zeroPlaneTrace
  apply mapBitTrace_cost_le
  intro degree hd
  unfold zeroRowTrace
  have h := mapBitTrace_cost_le (fun _ : ResidueWire => (false, 0)) residues 0
    (by intro r hr; simp)
  simpa using h

theorem zeroLayerTrace_value {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) :
    (zeroLayerTrace (nodeWires D) (degreeWires d) (residueWires p)).1 =
      tableBits (memoLayersNat (d := d) (p := p) D Z 0) := by
  simp only [zeroLayerTrace, zeroPlaneTrace, zeroRowTrace, mapBitTrace_value,
    nodeWires, degreeWires, residueWires, List.map_ofFn, Function.comp_def,
    memoLayersNat, tableBits_ofFn, fieldToBit_zero]



theorem rawLayersTrace_value {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) (t : ℕ) :
    (rawLayersTrace (nodeWires D) (zeroBits Z) (degreeWires d) p.bits
      (residueWires p) t).1 = tableBits (memoLayersNat (d := d) (p := p) D Z t) := by
  induction t with
  | zero => exact zeroLayerTrace_value D Z
  | succ t ih =>
      simp only [rawLayersTrace, memoLayersNat, ih]
      exact rawLayerTrace_refines D Z (memoLayersNat (d := d) (p := p) D Z t)

theorem rawLayersTrace_cost_le {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) (t : ℕ) :
    (rawLayersTrace (nodeWires D) (zeroBits Z) (degreeWires d) p.bits
      (residueWires p) t).2 ≤
      s * ((d + 1) * (p + 1) + 1) +
        t * (s * ((d + 1) * (p * (cellBitCostBound n s d p + 1) + 1) + 1) + 1) := by
  induction t with
  | zero =>
      have h := zeroLayerTrace_cost_le (nodeWires D) (degreeWires d) (residueWires p)
      simpa [rawLayersTrace, nodeWires, degreeWires, residueWires] using h
  | succ t ih =>
      have hp := rawLayersTrace_value (d := d) (p := p) D Z t
      have hnext := rawLayerTrace_cost_specialized (d := d) (p := p) D Z
        (memoLayersNat (d := d) (p := p) D Z t)
      simp only [rawLayersTrace, hp]
      rw [Nat.add_mul t 1]
      simp only [Nat.one_mul]
      omega



















end FbddLow.BinaryStorage





@[expose] public section

namespace FbddLow



theorem decodedArraysValidAtScanTrace_value {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array BitWord) (j : Fin s) :
    (decodedArraysValidAtScanTrace ops live j).1 =
      (decodedArraysValidAtBitTrace ops live j).1 := by
  letI : Inhabited (SparseBDD.Op n s) := ⟨.out false⟩
  have hdefault : (default : BitWord) = #[] := rfl
  simp only [decodedArraysValidAtScanTrace, rawArrayLookupTrace_value, hdefault]
  cases h : ops.getD j.val (.out false) <;>
    simp [h, decodedArraysValidAtBitTrace]

theorem decodedArraysValidAtScanTrace_cost_le {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array BitWord)
    (hsops : ops.size = s) (hslive : live.size = s)
    (hw : ∀ j : Fin s, (live.getD j.val #[]).size = n)
    (j : Fin s) :
    (decodedArraysValidAtScanTrace ops live j).2 ≤ 64 * n + 32 * s + 128 := by
  letI : Inhabited (SparseBDD.Op n s) := ⟨.out false⟩
  have hdefault : (default : BitWord) = #[] := rfl
  have hcurrent := rawArrayLookupTrace_cost_le live j.val
  have hop := rawArrayLookupTrace_cost_le ops j.val
  rw [hslive] at hcurrent
  rw [hsops] at hop
  have hj := j.isLt
  have hjSize := hw j
  have hc : (rawArrayLookupTrace live j.val).1.size = n := by
    rw [rawArrayLookupTrace_value]
    exact hw j
  cases he : ops.getD j.val (.out false) with
  | out b =>
      have hcheck := rawSubsetWithCopyTrace_cost
        (live.getD j.val #[]) (Array.replicate n false) (hw j) (by simp)
      simp only [decodedArraysValidAtScanTrace, rawArrayLookupTrace_value, hdefault, he]
      omega
  | test i l r =>
      have hleft := rawArrayLookupTrace_cost_le live l.val
      have hright := rawArrayLookupTrace_cost_le live r.val
      rw [hslive] at hleft hright
      have hbit := rawArrayLookupTrace_cost_le (live.getD j.val #[]) i.val
      rw [hw j] at hbit
      have hl := l.isLt
      have hr := r.isLt
      have hi := i.isLt
      have hleftSize := hw l
      have hrightSize := hw r
      have hleftCheck := rawSubsetEraseTrace_cost
        (live.getD l.val #[]) (live.getD j.val #[]) i (hw l) (hw j)
      have hrightCheck := rawSubsetEraseTrace_cost
        (live.getD r.val #[]) (live.getD j.val #[]) i (hw r) (hw j)
      simp only [decodedArraysValidAtScanTrace, rawArrayLookupTrace_value, hdefault, he]
      omega



theorem decodedArraysValidScanListTrace_value {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array BitWord) (js : List (Fin s)) :
    (decodedArraysValidScanListTrace ops live js).1 =
      (decodedArraysValidBitListTrace ops live js).1 := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [decodedArraysValidScanListTrace, decodedArraysValidBitListTrace,
      decodedArraysValidAtScanTrace_value, ih]

theorem decodedArraysValidScanListTrace_cost_le {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array BitWord)
    (hsops : ops.size = s) (hslive : live.size = s)
    (hw : ∀ j : Fin s, (live.getD j.val #[]).size = n) (js : List (Fin s)) :
    (decodedArraysValidScanListTrace ops live js).2 ≤
      js.length * (64 * n + 32 * s + 129) + 1 := by
  induction js with
  | nil => simp [decodedArraysValidScanListTrace]
  | cons j js ih =>
      have hj := decodedArraysValidAtScanTrace_cost_le ops live hsops hslive hw j
      simp only [decodedArraysValidScanListTrace, List.length_cons]
      ring_nf at *
      omega



theorem decodedArraysValidScanTrace_value {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array BitWord) :
    (decodedArraysValidScanTrace ops live).1 =
      (decodedArraysValidBitTrace ops live).1 := by
  exact decodedArraysValidScanListTrace_value ops live (List.finRange s)

theorem decodedArraysValidScanTrace_cost_le {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array BitWord)
    (hsops : ops.size = s) (hslive : live.size = s)
    (hw : ∀ j : Fin s, (live.getD j.val #[]).size = n) :
    (decodedArraysValidScanTrace ops live).2 ≤
      s * (64 * n + 32 * s + 130) + 2 := by
  have h := decodedArraysValidScanListTrace_cost_le ops live hsops hslive hw (List.finRange s)
  simp only [decodedArraysValidScanTrace, List.length_finRange] at *
  nlinarith






end FbddLow





@[expose] public section

namespace FbddLow



theorem decodedDagFinishBitTrace_matches {n s : ℕ} (root : Fin s)
    (ops : Array (SparseBDD.Op n s)) (liveBits : Array BitWord)
    (hs : liveBits.size = s) (hwidth : liveVectorsWidthOk (n := n) liveBits = true) :
    (decodedDagFinishBitTrace root ops liveBits hs hwidth).1 =
      decodedDagFinish root ops (liveBits.map (decodeFinsetBits (n := n))) := by
  simp [decodedDagFinishBitTrace, decodedDagFinish, decodeFinsetBitsArrayTrace_fst,
    hs, decodedArraysValidBitTrace_matches_checked ops liveBits hs hwidth]







theorem decodeDagBits_via_finish {n s : ℕ} (bits : EncodedDagBits n s) :
    decodeDagBits bits =
      if bits.rootBits.size = s then
        if bits.liveBits.size = s then
          if liveVectorsWidthOk (n := n) bits.liveBits = true then
            (decodeFinBits bits.rootBits).bind fun root =>
              (decodeNodeArray bits.opBits).bind fun ops =>
                decodedDagFinish root ops (bits.liveBits.map decodeFinsetBits)
          else none
        else none
      else none := by
  rfl

theorem decodeDagBitsBitTrace_matches {n s : ℕ} (bits : EncodedDagBits n s) :
    (decodeDagBitsBitTrace bits).1 = decodeDagBits bits := by
  rw [decodeDagBits_via_finish]
  by_cases hrootWidth : bits.rootBits.size = s
  · by_cases hliveSize : bits.liveBits.size = s
    · by_cases hwidth : liveVectorsWidthOk (n := n) bits.liveBits = true
      · cases hroot : decodeFinBits (N := s) bits.rootBits with
        | none =>
            simp [decodeDagBitsBitTrace, decodeDagBitFinishTrace, hrootWidth, hliveSize, hwidth,
              decodeFinBitsListTrace_fst, decodeFinBitsList_eq_decodeFinBits,
              decodeNodeArrayBitTrace_fst,
              liveVectorsWidthOkTrace_fst, hroot]
        | some root =>
            cases hops : decodeNodeArray bits.opBits with
            | none =>
                simp [decodeDagBitsBitTrace, decodeDagBitFinishTrace, hrootWidth, hliveSize, hwidth,
                  decodeFinBitsListTrace_fst, decodeFinBitsList_eq_decodeFinBits,
                  decodeNodeArrayBitTrace_fst,
                  liveVectorsWidthOkTrace_fst, hroot, hops]
            | some ops =>
                simp [decodeDagBitsBitTrace, decodeDagBitFinishTrace, hrootWidth, hliveSize, hwidth,
                  decodeFinBitsListTrace_fst, decodeFinBitsList_eq_decodeFinBits,
                  decodeNodeArrayBitTrace_fst,
                  liveVectorsWidthOkTrace_fst, hroot, hops,
                  decodedDagFinishBitTrace_matches]
      · simp [decodeDagBitsBitTrace, decodeDagBitFinishTrace, hrootWidth, hliveSize, hwidth,
          liveVectorsWidthOkTrace_fst]
    · simp [decodeDagBitsBitTrace, decodeDagBitFinishTrace, hrootWidth, hliveSize]
  · simp [decodeDagBitsBitTrace, decodeDagBitFinishTrace, hrootWidth]











end FbddLow




@[expose] public section

namespace FbddLow.BinaryStorage



theorem diffCellTrace_correct {n s m d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) (T : MemoLayer × MemoLayer)
    (k : Fin (d + 1)) (r : Fin p) :
    (diffCellTrace (tableBits T.1) (tableBits T.2) (oneHotIndex D.root.val)
      (oneHotIndex G.root.val) (oneHotIndex k.val) (oneHotIndex r.val)).1 =
      decide (memoPairCell D G T k r ≠ 0) := by
  simp only [diffCellTrace, getMemoBitTrace_correct]
  rw [← fieldToBit_add, fieldToBit_ne_zero]
  rfl

theorem diffCellTrace_cost_le (left right : List (List (List Bool)))
    (rootL rootR degree residue : List Bool) :
    (diffCellTrace left right rootL rootR degree residue).2 ≤
      2 * (rootL.length + rootR.length + 2 * degree.length + 2 * residue.length + 6) + 7 := by
  have hl := getMemoBitTrace_cost_le left rootL degree residue
  have hr := getMemoBitTrace_cost_le right rootR degree residue
  dsimp only [diffCellTrace]
  omega



theorem anyBitTrace_value {α : Type} (f : α → Bool × ℕ) (xs : List α) :
    (anyBitTrace f xs).1 = xs.any (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases h : (f x).1 <;> simp [anyBitTrace, h, ih]

theorem anyBitTrace_cost_le {α : Type} (f : α → Bool × ℕ) (xs : List α)
    (B : ℕ) (h : ∀ x ∈ xs, (f x).2 ≤ B) :
    (anyBitTrace f xs).2 ≤ xs.length * (B + 1) + 1 := by
  induction xs with
  | nil => simp [anyBitTrace]
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht : ∀ y ∈ xs, (f y).2 ≤ B := by
        intro y hy
        exact h y (by simp [hy])
      have hr := ih ht
      dsimp only [anyBitTrace]
      split <;> simp only [List.length_cons, Nat.add_mul, Nat.one_mul] <;> omega



theorem scanDegreeBitTrace_correct {n s m d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) (T : MemoLayer × MemoLayer)
    (k : Fin (d + 1)) :
    (scanDegreeBitTrace (tableBits T.1) (tableBits T.2) (oneHotIndex D.root.val)
      (oneHotIndex G.root.val) (oneHotIndex k.val) (residueWires p)).1 =
      memoExactAt (p := p) D G T k := by
  unfold scanDegreeBitTrace
  rw [anyBitTrace_value, Bool.eq_iff_iff]
  simp only [List.any_eq_true, residueWires, List.mem_ofFn, memoExactAt,
    decide_eq_true_eq, memoExactResidues, Finset.Nonempty, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨wire, ⟨ri, rfl⟩, h⟩
    refine ⟨ri, ?_⟩
    simpa [diffCellTrace_correct] using h
  · rintro ⟨ri, h⟩
    refine ⟨(oneHotIndex ri.val, ri.val.bits), ⟨ri, rfl⟩, ?_⟩
    simpa [diffCellTrace_correct] using h



theorem diffCellTrace_cost_specialized {n s m d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (left right : List (List (List Bool))) (k : Fin (d + 1)) (r : Fin p) :
    (diffCellTrace left right (oneHotIndex D.root.val) (oneHotIndex G.root.val)
      (oneHotIndex k.val) (oneHotIndex r.val)).2 ≤ diffCellBitCostBound n s m d p := by
  have h := diffCellTrace_cost_le left right (oneHotIndex D.root.val)
    (oneHotIndex G.root.val) (oneHotIndex k.val) (oneHotIndex r.val)
  simp only [oneHotIndex_length] at h
  have hl := D.root.isLt
  have hr := G.root.isLt
  have hk := k.isLt
  have hri := r.isLt
  unfold diffCellBitCostBound
  omega

theorem scanDegreeBitTrace_cost_le {n s m d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (left right : List (List (List Bool))) (k : Fin (d + 1)) :
    (scanDegreeBitTrace left right (oneHotIndex D.root.val) (oneHotIndex G.root.val)
      (oneHotIndex k.val) (residueWires p)).2 ≤
        p * (diffCellBitCostBound n s m d p + 1) + 1 := by
  unfold scanDegreeBitTrace
  have h := anyBitTrace_cost_le
    (fun wire : ResidueWire => diffCellTrace left right (oneHotIndex D.root.val)
      (oneHotIndex G.root.val) (oneHotIndex k.val) wire.1)
    (residueWires p) (diffCellBitCostBound n s m d p) (by
    intro wire hw
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hw
    exact diffCellTrace_cost_specialized D G left right k r)
  simpa [residueWires] using h



theorem buildAndScanBitTrace_correct {n s m d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) (Z : Finset (Fin n))
    (k : Fin (d + 1)) :
    (buildAndScanBitTrace (nodeWires D) (nodeWires G) (zeroBits Z) (degreeWires d)
      p.bits (residueWires p) (oneHotIndex D.root.val) (oneHotIndex G.root.val)
      (oneHotIndex k.val) s m).1 =
      memoExactAt (p := p) D G (memoPairTables D G Z d p) k := by
  simp only [buildAndScanBitTrace, rawLayersTrace_value, memoPairTables]
  exact scanDegreeBitTrace_correct (d := d) (p := p) D G
    (memoLayersNat (d := d) (p := p) D Z s,
      memoLayersNat (d := d) (p := p) G Z m) k

theorem buildAndScanBitTrace_cost_le {n s m d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) (Z : Finset (Fin n))
    (k : Fin (d + 1)) :
    (buildAndScanBitTrace (nodeWires D) (nodeWires G) (zeroBits Z) (degreeWires d)
      p.bits (residueWires p) (oneHotIndex D.root.val) (oneHotIndex G.root.val)
      (oneHotIndex k.val) s m).2 ≤
      (s * ((d + 1) * (p + 1) + 1) +
        s * (s * ((d + 1) * (p * (cellBitCostBound n s d p + 1) + 1) + 1) + 1)) +
      (m * ((d + 1) * (p + 1) + 1) +
        m * (m * ((d + 1) * (p * (cellBitCostBound n m d p + 1) + 1) + 1) + 1)) +
      (p * (diffCellBitCostBound n s m d p + 1) + 1) + 1 := by
  have hl := rawLayersTrace_cost_le (d := d) (p := p) D Z s
  have hr := rawLayersTrace_cost_le (d := d) (p := p) G Z m
  have hq := scanDegreeBitTrace_cost_le (p := p) D G
    (rawLayersTrace (nodeWires D) (zeroBits Z) (degreeWires d) p.bits (residueWires p) s).1
    (rawLayersTrace (nodeWires G) (zeroBits Z) (degreeWires d) p.bits (residueWires p) m).1 k
  dsimp only [buildAndScanBitTrace]
  omega











end FbddLow.BinaryStorage






@[expose] public section

namespace FbddLow



theorem decodedDagFinish_map_toRaw {n s : ℕ} (root : Fin s)
    (ops : Array (SparseBDD.Op n s)) (live : Array BitWord)
    (hs : live.size = s) (hw : liveVectorsWidthOk (n := n) live = true) :
    (decodedDagFinish root ops (live.map (decodeFinsetBits (n := n)))).map
      ArrayEncodedDag.toRaw =
      if ops.size = s ∧ (decodedArraysValidBitTrace ops live).1 = true then
        some ⟨root, ops⟩ else none := by
  have hv := decodedArraysValidBitTrace_matches_checked ops live hs hw
  by_cases ho : ops.size = s
  · by_cases ht : (decodedArraysValidBitTrace ops live).1 = true
    · simp [decodedDagFinish, ArrayEncodedDag.toRaw, hs, ho, ht, ← hv]
    · simp [decodedDagFinish, hs, ho, ht, ← hv]
  · simp [decodedDagFinish, ho]

theorem decodeDagRawFinishTrace_matches {n s : ℕ} (bits : EncodedDagBits n s)
    (root : Option (Fin s)) (ops : Option (Array (SparseBDD.Op n s)))
    (width : Bool) (hwidthEq : width = liveVectorsWidthOk (n := n) bits.liveBits) :
    (decodeDagRawFinishTrace bits root ops width hwidthEq).1 =
      (decodeDagBitFinishTrace bits root ops width hwidthEq).1.map ArrayEncodedDag.toRaw := by
  by_cases hr : bits.rootBits.size = s
  · by_cases hs : bits.liveBits.size = s
    · by_cases hw : width = true
      · have hwidth : liveVectorsWidthOk (n := n) bits.liveBits = true :=
          hwidthEq.symm.trans hw
        cases root with
        | none => simp [decodeDagRawFinishTrace, decodeDagBitFinishTrace, hr, hs, hw]
        | some r =>
            cases ops with
            | none => simp [decodeDagRawFinishTrace, decodeDagBitFinishTrace, hr, hs, hw]
            | some o =>
                by_cases ho : o.size = s
                · by_cases hv : (decodedArraysValidBitTrace o bits.liveBits).1 = true <;>
                    simp [decodeDagRawFinishTrace, decodeDagBitFinishTrace, hr, hs, hw,
                      decodedArraysValidScanTrace_value, decodedDagFinishBitTrace_matches,
                      decodedDagFinish_map_toRaw r o bits.liveBits hs hwidth, ho, hv]
                · simp [decodeDagRawFinishTrace, decodeDagBitFinishTrace, hr, hs, hw,
                    decodedDagFinishBitTrace_matches,
                    decodedDagFinish_map_toRaw r o bits.liveBits hs hwidth, ho]
      · simp [decodeDagRawFinishTrace, decodeDagBitFinishTrace, hr, hs, hw]
    · simp [decodeDagRawFinishTrace, decodeDagBitFinishTrace, hr, hs]
  · simp [decodeDagRawFinishTrace, decodeDagBitFinishTrace, hr]

theorem decodeDagRawFinishTrace_cost_le {n s : ℕ} (bits : EncodedDagBits n s)
    (root : Option (Fin s)) (ops : Option (Array (SparseBDD.Op n s)))
    (width : Bool) (hwidthEq : width = liveVectorsWidthOk (n := n) bits.liveBits) :
    (decodeDagRawFinishTrace bits root ops width hwidthEq).2 ≤
      s * (64 * n + 32 * s + 130) + 3 := by
  by_cases hr : bits.rootBits.size = s
  · by_cases hs : bits.liveBits.size = s
    · by_cases hw : width = true
      · have hwidth : liveVectorsWidthOk (n := n) bits.liveBits = true :=
          hwidthEq.symm.trans hw
        cases root with
        | none => simp [decodeDagRawFinishTrace, hr, hs, hw]
        | some r =>
            cases ops with
            | none => simp [decodeDagRawFinishTrace, hr, hs, hw]
            | some o =>
                by_cases ho : o.size = s
                · have hv := decodedArraysValidScanTrace_cost_le o bits.liveBits ho hs
                    (liveVectorsWidthOk_getD bits.liveBits hs hwidth)
                  simp [decodeDagRawFinishTrace, hr, hs, hw, ho]
                  omega
                · simp [decodeDagRawFinishTrace, hr, hs, hw, ho]
      · simp [decodeDagRawFinishTrace, hr, hs, hw]
    · simp [decodeDagRawFinishTrace, hr, hs]
  · simp [decodeDagRawFinishTrace, hr]



theorem decodeDagRawTrace_matches {n s : ℕ} (bits : EncodedDagBits n s) :
    (decodeDagRawTrace bits).1 = (decodeDagBits bits).map ArrayEncodedDag.toRaw := by
  rw [← decodeDagBitsBitTrace_matches bits]
  exact decodeDagRawFinishTrace_matches bits _ _ _ _

theorem decodeDagRawTrace_cost_le {n s : ℕ} (bits : EncodedDagBits n s) :
    (decodeDagRawTrace bits).2 ≤
      3 + ((3 * s + 13) * bits.rootBits.size + 2) +
      (bits.opBits.size * (bitNodeDecodeCost n s + 3) + 1) +
      (2 * bits.liveBits.size + 1) + (s * (64 * n + 32 * s + 130) + 3) := by
  have hroot := decodeFinBitsListTrace_cost_le (N := s) bits.rootBits
  have hops := decodeNodeArrayBitTrace_cost_le bits.opBits
  have hwidth := liveVectorsWidthOkTrace_cost_le (n := n) bits.liveBits
  have hfinish := decodeDagRawFinishTrace_cost_le bits
    (decodeFinBitsListTrace (N := s) bits.rootBits).1
    (decodeNodeArrayBitTrace bits.opBits).1
    (liveVectorsWidthOkTrace (n := n) bits.liveBits).1
    (liveVectorsWidthOkTrace_fst bits.liveBits)
  simp only [decodeDagRawTrace]
  omega






end FbddLow




@[expose] public section

namespace FbddLow.BinaryStorage

open FbddLow.BinaryOps



theorem succBitsTrace_cost_le (xs : List Bool) :
    (succBitsTrace xs).2 ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [succBitsTrace]
  | cons x xs ih =>
      cases x <;> simp [succBitsTrace] <;> omega

theorem succBitsTrace_bits (n : ℕ) :
    (succBitsTrace n.bits).1 = (n + 1).bits := by
  induction n using Nat.binaryRec' with
  | zero => simp [succBitsTrace]
  | bit b n h ih =>
      cases b with
      | false =>
          rw [Nat.bits_append_bit n false h]
          have heq : Nat.bit false n + 1 = Nat.bit true n := by simp [Nat.bit]
          rw [heq, Nat.bits_append_bit n true (by simp)]
          rfl
      | true =>
          rw [Nat.bits_append_bit n true h]
          have heq : Nat.bit true n + 1 = Nat.bit false (n + 1) := by
            simp [Nat.bit]; omega
          rw [heq, Nat.bits_append_bit (n + 1) false (by omega)]
          simp [succBitsTrace, ih]



theorem indexBitsTrace_value (i : ℕ) :
    (indexBitsTrace (oneHotIndex i)).1 = i.bits := by
  induction i with
  | zero => rfl
  | succ i ih =>
      have h : oneHotIndex (i + 1) = false :: oneHotIndex i := by
        simp [oneHotIndex, List.replicate_succ]
      simp only [h, indexBitsTrace, ih]
      exact succBitsTrace_bits i

theorem indexBitsTrace_cost_le (i : ℕ) :
    (indexBitsTrace (oneHotIndex i)).2 ≤ (i + 1) * (i + 2) := by
  induction i with
  | zero => simp [indexBitsTrace, oneHotIndex]
  | succ i ih =>
      have h : oneHotIndex (i + 1) = false :: oneHotIndex i := by
        simp [oneHotIndex, List.replicate_succ]
      have hc := succBitsTrace_cost_le (indexBitsTrace (oneHotIndex i)).1
      rw [indexBitsTrace_value] at hc
      have hl := bitsLength_le_value i
      simp only [h, indexBitsTrace, indexBitsTrace_value]
      nlinarith



theorem wireRangeTrace_value (n : ℕ) :
    (wireRangeTrace n).1 =
      (List.range n).map (fun i => (oneHotIndex i, i.bits)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [wireRangeTrace, ih, oneHotIndexTrace_value, indexBitsTrace_value,
        List.range_succ]

theorem wireRangeTrace_length (n : ℕ) : (wireRangeTrace n).1.length = n := by
  rw [wireRangeTrace_value]
  simp

theorem wireRangeTrace_cost_le (n : ℕ) :
    (wireRangeTrace n).2 ≤ (n + 1) ^ 4 := by
  induction n with
  | zero => simp [wireRangeTrace]
  | succ n ih =>
      have hi := indexBitsTrace_cost_le n
      simp only [wireRangeTrace, oneHotIndexTrace_value, oneHotIndexTrace_cost,
        wireRangeTrace_length]
      nlinarith [Nat.zero_le (n * n), Nat.zero_le (n * n * n)]

theorem residueWires_eq_wireRange (p : ℕ) :
    residueWires p = (wireRangeTrace p).1 := by
  rw [wireRangeTrace_value]
  apply List.ext_getElem
  · simp [residueWires]
  · intro i h₁ h₂
    simp [residueWires]



theorem degreeWireTrace_value (d : ℕ) : (degreeWireTrace d).1 = degreeWires d := by
  simp only [degreeWireTrace, mapBitTrace_value, ← residueWires_eq_wireRange]
  simp [residueWires, degreeWires, List.map_ofFn, Function.comp_def]

theorem degreeWireTrace_cost_le (d : ℕ) :
    (degreeWireTrace d).2 ≤ (d + 2) ^ 4 + 2 * (d + 1) + 1 := by
  have hw := wireRangeTrace_cost_le (d + 1)
  have hm := mapBitTrace_cost_le (fun w : ResidueWire => (w.1, 1))
    (wireRangeTrace (d + 1)).1 1 (by simp)
  simp only [wireRangeTrace_length] at hm
  dsimp only [degreeWireTrace]
  nlinarith



theorem modulusWireTrace_value (p : ℕ) : (modulusWireTrace p).1 = p.bits := by
  simp [modulusWireTrace, oneHotIndexTrace_value, indexBitsTrace_value]

theorem modulusWireTrace_cost_le (p : ℕ) :
    (modulusWireTrace p).2 ≤ (p + 1) + (p + 1) * (p + 2) + 1 := by
  have h := indexBitsTrace_cost_le p
  simp only [modulusWireTrace, oneHotIndexTrace_value, oneHotIndexTrace_cost]
  omega





theorem preparedQueryBitTrace_correct {n s m d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) (Z : Finset (Fin n))
    (k : Fin (d + 1)) :
    (preparedQueryBitTrace (nodeWires D) (nodeWires G) (zeroBits Z)
      d p D.root.val G.root.val k.val s m).1 =
      memoExactAt (p := p) D G (memoPairTables D G Z d p) k := by
  simp only [preparedQueryBitTrace, degreeWireTrace_value, modulusWireTrace_value,
    ← residueWires_eq_wireRange, oneHotIndexTrace_value]
  exact buildAndScanBitTrace_correct D G Z k



theorem preparedQueryBitTrace_cost_le {n s m d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) (Z : Finset (Fin n))
    (k : Fin (d + 1)) :
    (preparedQueryBitTrace (nodeWires D) (nodeWires G) (zeroBits Z)
      d p D.root.val G.root.val k.val s m).2 ≤ preparedQueryBitCostBound n s m d p := by
  have hd := degreeWireTrace_cost_le d
  have hp := wireRangeTrace_cost_le p
  have hmod := modulusWireTrace_cost_le p
  have hquery : (buildAndScanBitTrace (nodeWires D) (nodeWires G) (zeroBits Z)
      (degreeWires d) p.bits (residueWires p) (oneHotIndex D.root.val)
      (oneHotIndex G.root.val) (oneHotIndex k.val) s m).2 ≤
        bitBuildCostBound n s m d p := by
    simpa [bitBuildCostBound] using buildAndScanBitTrace_cost_le D G Z k
  have hl := D.root.isLt
  have hr := G.root.isLt
  have hk := k.isLt
  simp only [preparedQueryBitTrace, degreeWireTrace_value, modulusWireTrace_value,
    ← residueWires_eq_wireRange, oneHotIndexTrace_value, oneHotIndexTrace_cost]
  unfold preparedQueryBitCostBound
  omega















end FbddLow.BinaryStorage




@[expose] public section

namespace FbddLow.BinaryStorage



theorem rangeTrace_value (n : ℕ) : (rangeTrace n).1 = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rangeTrace, ih, List.range_succ]

theorem rangeTrace_cost_le (n : ℕ) : (rangeTrace n).2 ≤ (n + 1) ^ 2 := by
  induction n with
  | zero => simp [rangeTrace]
  | succ n ih =>
      simp only [rangeTrace, rangeTrace_value, List.length_range]
      nlinarith

theorem preparedQueryBitCostBound_mono {n s m d p q : ℕ} (h : p ≤ q) :
    preparedQueryBitCostBound n s m d p ≤ preparedQueryBitCostBound n s m d q := by
  unfold preparedQueryBitCostBound bitBuildCostBound cellBitCostBound diffCellBitCostBound
  dsimp only
  gcongr



theorem boundedDegreeBitTrace_correct {n s m d cap : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) (Z : Finset (Fin n))
    (k : Fin (d + 1)) :
    (boundedDegreeBitTrace (nodeWires D) (nodeWires G) (zeroBits Z)
      d cap D.root.val G.root.val k.val s m).1 = true ↔
      ∃ q < cap, memoExactAt (p := q + 1) D G
        (memoPairTables D G Z d (q + 1)) k = true := by
  simp only [boundedDegreeBitTrace, rangeTrace_value, anyBitTrace_value, List.any_eq_true,
    List.mem_range, preparedQueryBitTrace_correct]

theorem boundedDegreeBitTrace_enumerated {n s m d cap : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) (Z : Finset (Fin n))
    (k : Fin (d + 1)) :
    (boundedDegreeBitTrace (nodeWires D) (nodeWires G) (zeroBits Z)
      d cap D.root.val G.root.val k.val s m).1 = true ↔
      ∃ p, (p, k.val) ∈ memoEnumerateBounded (d := d) (cap := cap) D G Z := by
  rw [boundedDegreeBitTrace_correct]
  constructor
  · rintro ⟨q, hq, hquery⟩
    have hslot := (memoExactAt_correct (d := d) (p := q + 1) D G Z
      (memoPairTables D G Z d (q + 1)) rfl rfl k).mp hquery
    refine ⟨q + 1, (memoEnumerateBounded_mem_iff D G Z (q + 1) k.val).mpr ?_⟩
    exact ⟨by omega, by omega, by have h := k.isLt; omega, hslot⟩
  · rintro ⟨p, hmem⟩
    have hslot := (memoEnumerateBounded_mem_iff (d := d) (cap := cap) D G Z p k.val).mp hmem
    cases p with
    | zero => omega
    | succ q =>
        have hquery := (memoExactAt_correct (d := d) (p := q + 1) D G Z
          (memoPairTables D G Z d (q + 1)) rfl rfl k).mpr hslot.2.2.2
        exact ⟨q, by omega, hquery⟩

theorem boundedDegreeBitTrace_candidate {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) (U : Finset (Fin n))
    (k : Fin (d + 1))
    (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S) :
    (boundedDegreeBitTrace (nodeWires D) (nodeWires G) (zeroBits (Finset.univ \ U))
      d (SparseBDD.cap n S) D.root.val G.root.val k.val s m).1 = true ↔
      (degreeCandidates (lowPart (SparseBDD.diff D G) d) k.val U).Nonempty := by
  rw [boundedDegreeBitTrace_enumerated]
  exact memoEnumeratedDegree_iff_candidate D G d S k.val U hcard

theorem boundedDegreeBitTrace_cost_le {n s m d cap : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) (Z : Finset (Fin n))
    (k : Fin (d + 1)) :
    (boundedDegreeBitTrace (nodeWires D) (nodeWires G) (zeroBits Z)
      d cap D.root.val G.root.val k.val s m).2 ≤
      (cap + 1) ^ 2 + cap * (preparedQueryBitCostBound n s m d cap + cap + 3) + 2 := by
  have hrange := rangeTrace_cost_le cap
  let f := fun q : ℕ =>
    let r := preparedQueryBitTrace (nodeWires D) (nodeWires G) (zeroBits Z)
      d (q + 1) D.root.val G.root.val k.val s m
    (r.1, r.2 + q + 2)
  have hscan := anyBitTrace_cost_le f (rangeTrace cap).1
    (preparedQueryBitCostBound n s m d cap + cap + 2) (by
      intro q hq
      rw [rangeTrace_value] at hq
      have hq' := List.mem_range.mp hq
      have hc := preparedQueryBitTrace_cost_le (p := q + 1) D G Z k
      have hm := preparedQueryBitCostBound_mono (n := n) (s := s) (m := m) (d := d)
        (p := q + 1) (q := cap) (by omega)
      dsimp only [f]
      omega)
  simp only [rangeTrace_value, List.length_range] at hscan
  dsimp only [boundedDegreeBitTrace]
  change (rangeTrace cap).2 + (anyBitTrace f (rangeTrace cap).1).2 + 1 ≤ _
  rw [rangeTrace_value]
  simp only [Nat.add_assoc, Nat.reduceAdd] at hscan ⊢
  omega









end FbddLow.BinaryStorage




@[expose] public section

namespace FbddLow.BinaryStorage



theorem firstBitTrace_value {α : Type} (f : α → Bool × ℕ) (xs : List α) :
    (firstBitTrace f xs).1 = xs.find? (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases h : (f x).1 <;> simp [firstBitTrace, h, ih]

theorem firstBitTrace_cost_le {α : Type} (f : α → Bool × ℕ) (xs : List α)
    (B : ℕ) (h : ∀ x ∈ xs, (f x).2 ≤ B) :
    (firstBitTrace f xs).2 ≤ xs.length * (B + 1) + 1 := by
  induction xs with
  | nil => simp [firstBitTrace]
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht : ∀ y ∈ xs, (f y).2 ≤ B := by
        intro y hy
        exact h y (by simp [hy])
      have hr := ih ht
      dsimp only [firstBitTrace]
      split <;> simp only [List.length_cons, Nat.add_mul, Nat.one_mul] <;> omega



theorem degreeCandidate_le {n s m d : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) (k : ℕ)
    (h : (degreeCandidates (lowPart (SparseBDD.diff D G) d) k Finset.univ).Nonempty) :
    k ≤ d := by
  obtain ⟨T, hT⟩ := h
  rcases Finset.mem_filter.mp hT with ⟨hA, hdeg, hsub⟩
  have hbound := (Finset.mem_filter.mp hA).2
  omega

theorem leastDegreeBitTrace_spec {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S) (δ : ℕ) :
    (leastDegreeBitTrace (nodeWires D) (nodeWires G) (zeroBits (∅ : Finset (Fin n))) d (SparseBDD.cap n S)
      D.root.val G.root.val s m).1 = some δ ↔
      δ ≤ d ∧ (degreeCandidates (lowPart (SparseBDD.diff D G) d) δ Finset.univ).Nonempty ∧
        ∀ j < δ, ¬ (degreeCandidates (lowPart (SparseBDD.diff D G) d) j Finset.univ).Nonempty := by
  simp only [leastDegreeBitTrace, rangeTrace_value, firstBitTrace_value,
    List.find?_range_eq_some, List.mem_range]
  constructor
  · rintro ⟨hδ, hbound, hprev⟩
    have hk : δ < d + 1 := hbound
    have hquery := boundedDegreeBitTrace_candidate D G Finset.univ ⟨δ, hk⟩ hcard
    simp only [Finset.sdiff_self] at hquery
    refine ⟨by omega, hquery.mp hδ, ?_⟩
    intro j hj hc
    have hjbound : j < d + 1 := by omega
    have hjquery := boundedDegreeBitTrace_candidate D G Finset.univ ⟨j, hjbound⟩ hcard
    simp only [Finset.sdiff_self] at hjquery
    have hit := hjquery.mpr hc
    have miss := hprev j hj
    simp [hit] at miss
  · rintro ⟨hbound, hc, hprev⟩
    have hk : δ < d + 1 := by omega
    have hquery := boundedDegreeBitTrace_candidate D G Finset.univ ⟨δ, hk⟩ hcard
    simp only [Finset.sdiff_self] at hquery
    refine ⟨hquery.mpr hc, by omega, ?_⟩
    intro j hj
    have hjbound : j < d + 1 := by omega
    have hjquery := boundedDegreeBitTrace_candidate D G Finset.univ ⟨j, hjbound⟩ hcard
    simp only [Finset.sdiff_self] at hjquery
    have hnot := hprev j hj
    cases hbit : (boundedDegreeBitTrace (nodeWires D) (nodeWires G) (zeroBits (∅ : Finset (Fin n)))
      d (SparseBDD.cap n S) D.root.val G.root.val j s m).1 <;> simp
    exact (hnot (hjquery.mp hbit)).elim

theorem leastDegreeBitTrace_eq_memo {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S) :
    (leastDegreeBitTrace (nodeWires D) (nodeWires G) (zeroBits (∅ : Finset (Fin n)))
      d (SparseBDD.cap n S) D.root.val G.root.val s m).1 =
        memoLeastDegree (d := d) (S := S) D G := by
  cases htrace : (leastDegreeBitTrace (nodeWires D) (nodeWires G)
      (zeroBits (∅ : Finset (Fin n))) d (SparseBDD.cap n S)
      D.root.val G.root.val s m).1 with
  | none =>
      cases hmemo : memoLeastDegree (d := d) (S := S) D G with
      | none => rfl
      | some δ =>
          have hs := memoLeastDegree_spec D G d S δ hcard hmemo
          have hd := degreeCandidate_le D G δ hs.1
          have ht := (leastDegreeBitTrace_spec D G hcard δ).mpr
            ⟨hd, hs.1, by
              intro j hj hc
              have hm := hs.2 j hc
              omega⟩
          rw [htrace] at ht
          contradiction
  | some δ =>
      have hs := (leastDegreeBitTrace_spec D G hcard δ).mp htrace
      obtain ⟨T, hT⟩ := hs.2.1
      have hlow : (lowPart (SparseBDD.diff D G) d).Nonempty :=
        ⟨T, (Finset.mem_filter.mp hT).1⟩
      obtain ⟨ρ, hρ⟩ := (memoLeastDegree_isSome_iff D G d S hcard).mpr hlow
      have hρspec := memoLeastDegree_spec D G d S ρ hcard hρ
      have hle : ρ ≤ δ := hρspec.2 δ hs.2.1
      have hge : δ ≤ ρ := by
        by_contra h
        have hlt : ρ < δ := by omega
        exact hs.2.2 ρ hlt hρspec.1
      have heq : ρ = δ := by omega
      simpa [heq] using hρ.symm

theorem leastDegreeBitTrace_cost_le {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) :
    (leastDegreeBitTrace (nodeWires D) (nodeWires G) (zeroBits (∅ : Finset (Fin n))) d (SparseBDD.cap n S)
      D.root.val G.root.val s m).2 ≤
      (d + 2) ^ 2 + (d + 1) * (boundedDegreeBitCostBound n s m d S + 1) + 2 := by
  have hrange := rangeTrace_cost_le (d + 1)
  have heq : d + 1 + 1 = d + 2 := by omega
  rw [heq] at hrange
  let f := fun k : ℕ => boundedDegreeBitTrace (nodeWires D) (nodeWires G) (zeroBits (∅ : Finset (Fin n)))
    d (SparseBDD.cap n S) D.root.val G.root.val k s m
  have hscan := firstBitTrace_cost_le f (rangeTrace (d + 1)).1
    (boundedDegreeBitCostBound n s m d S) (by
      intro k hk
      rw [rangeTrace_value] at hk
      have hk' := List.mem_range.mp hk
      have h := boundedDegreeBitTrace_cost_le (d := d) (cap := SparseBDD.cap n S)
        D G ∅ ⟨k, hk'⟩
      simpa [f, boundedDegreeBitCostBound] using h)
  simp only [rangeTrace_value, List.length_range] at hscan
  dsimp only [leastDegreeBitTrace]
  change (rangeTrace (d + 1)).2 + (firstBitTrace f (rangeTrace (d + 1)).1).2 + 1 ≤ _
  rw [rangeTrace_value]
  omega







end FbddLow.BinaryStorage




@[expose] public section

namespace FbddLow.BinaryStorage

theorem writeAt_eq_set (xs : List Bool) (i : ℕ) (b : Bool) :
    writeAt xs i b = xs.set i b := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i => simp [writeAt, ih]

theorem zeroBits_empty (n : ℕ) : zeroBits (∅ : Finset (Fin n)) = List.replicate n false := by
  simp [zeroBits]

theorem zeroBits_insert {n : ℕ} (Z : Finset (Fin n)) (i : Fin n) :
    (writeTrace (zeroBits Z) (oneHotIndex i.val) true).1 = zeroBits (insert i Z) := by
  rw [oneHotIndex, writeTrace_oneHot, writeAt_eq_set]
  apply List.ext_getElem
  · simp [zeroBits]
  · intro j h₁ h₂
    by_cases h : i.val = j
    · simp [zeroBits, h, Fin.ext_iff]
    · simp [zeroBits, h, Fin.ext_iff, Ne.symm h]

theorem complement_erase {n : ℕ} (U : Finset (Fin n)) (i : Fin n) :
    insert i (Finset.univ \ U) = Finset.univ \ (U.erase i) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_erase]
  tauto



theorem greedyStepBitTrace_value {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (U R : Finset (Fin n)) (i : Fin n) (k : Fin (d + 1))
    (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S) :
    (greedyStepBitTrace (nodeWires D) (nodeWires G) (zeroBits (Finset.univ \ U))
      d (SparseBDD.cap n S) D.root.val G.root.val k.val s m i.val).1 =
      zeroBits (Finset.univ \ (memoZeroStepState (d := d) (S := S) D G k.val U R i).1) := by
  have hbit : (boundedDegreeBitTrace (nodeWires D) (nodeWires G)
      (zeroBits (Finset.univ \ U.erase i)) d (SparseBDD.cap n S)
      D.root.val G.root.val k.val s m).1 =
        memoDegreeHit (d := d) (S := S) D G (Finset.univ \ U.erase i) k.val := by
    rw [Bool.eq_iff_iff]
    exact (boundedDegreeBitTrace_candidate D G (U.erase i) k hcard).trans
      (memoDegreeHit_iff_candidate D G d S k.val (U.erase i) hcard).symm
  simp only [greedyStepBitTrace, oneHotIndexTrace_value, zeroBits_insert, complement_erase,
    hbit]
  cases h : memoDegreeHit (d := d) (S := S) D G (Finset.univ \ U.erase i) k.val <;>
    simp [h, memoZeroStepState]



theorem greedyStepBitTrace_cost_le {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (U : Finset (Fin n)) (i : Fin n) (k : Fin (d + 1)) :
    (greedyStepBitTrace (nodeWires D) (nodeWires G) (zeroBits (Finset.univ \ U))
      d (SparseBDD.cap n S) D.root.val G.root.val k.val s m i.val).2 ≤
      boundedDegreeBitCostBound n s m d S + 3 * n + 6 := by
  have hwrite := writeTrace_cost_le (zeroBits (Finset.univ \ U)) (oneHotIndex i.val) true
  simp only [oneHotIndex_length] at hwrite
  have hquery := boundedDegreeBitTrace_cost_le (d := d) (cap := SparseBDD.cap n S)
    D G (insert i (Finset.univ \ U)) k
  have hi := i.isLt
  simp only [greedyStepBitTrace, oneHotIndexTrace_value, oneHotIndexTrace_cost,
    zeroBits_insert]
  unfold boundedDegreeBitCostBound
  dsimp only
  omega







end FbddLow.BinaryStorage




@[expose] public section

namespace FbddLow.BinaryStorage



theorem greedyRunBitTrace_value {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) (k : Fin (d + 1))
    (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S)
    (vars : List (Fin n)) (U R : Finset (Fin n)) :
    (greedyRunBitTrace (nodeWires D) (nodeWires G) d (SparseBDD.cap n S)
      D.root.val G.root.val k.val s m (vars.map Fin.val) (zeroBits (Finset.univ \ U))).1 =
      zeroBits (Finset.univ \ (memoZeroRunState (d := d) (S := S) D G k.val vars (U, R)).1) := by
  induction vars generalizing U R with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.map_cons, greedyRunBitTrace, memoZeroRunState]
      rw [greedyStepBitTrace_value D G U R i k hcard]
      exact ih _ _

theorem greedyRunBitTrace_cost_le {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) (k : Fin (d + 1))
    (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S)
    (vars : List (Fin n)) (U R : Finset (Fin n)) :
    (greedyRunBitTrace (nodeWires D) (nodeWires G) d (SparseBDD.cap n S)
      D.root.val G.root.val k.val s m (vars.map Fin.val) (zeroBits (Finset.univ \ U))).2 ≤
      vars.length * (boundedDegreeBitCostBound n s m d S + 3 * n + 7) + 1 := by
  induction vars generalizing U R with
  | nil => simp [greedyRunBitTrace]
  | cons i rest ih =>
      have hv := greedyStepBitTrace_value D G U R i k hcard
      have hs := greedyStepBitTrace_cost_le (S := S) D G U i k
      have ht := ih (memoZeroStepState (d := d) (S := S) D G k.val U R i).1
        (memoZeroStepState (d := d) (S := S) D G k.val U R i).2
      simp only [List.map_cons, greedyRunBitTrace, hv, List.length_cons]
      simp only [Nat.add_mul, Nat.one_mul]
      omega




end FbddLow.BinaryStorage




@[expose] public section

namespace FbddLow.BinaryStorage



theorem falseMaskTrace_value (n : ℕ) :
    (falseMaskTrace n).1 = zeroBits (∅ : Finset (Fin n)) := by
  rw [zeroBits_empty]
  induction n with
  | zero => rfl
  | succ n ih => simp [falseMaskTrace, ih, List.replicate_succ]

theorem falseMaskTrace_cost (n : ℕ) : (falseMaskTrace n).2 = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [falseMaskTrace, ih]

theorem finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem greedyStepBitTrace_length (nodesL nodesR : List BitNode) (mask : List Bool)
    (d cap rootL rootR degree tL tR i : ℕ) :
    (greedyStepBitTrace nodesL nodesR mask d cap rootL rootR degree tL tR i).1.length =
      mask.length := by
  simp only [greedyStepBitTrace]
  split <;> simp [writeTrace_length]

theorem greedyRunBitTrace_length (nodesL nodesR : List BitNode)
    (d cap rootL rootR degree tL tR : ℕ) (vars : List ℕ) (mask : List Bool) :
    (greedyRunBitTrace nodesL nodesR d cap rootL rootR degree tL tR vars mask).1.length =
      mask.length := by
  induction vars generalizing mask with
  | nil => rfl
  | cons i rest ih =>
      simp only [greedyRunBitTrace]
      rw [ih, greedyStepBitTrace_length]

theorem invert_zeroBits {n : ℕ} (U : Finset (Fin n)) :
    (zeroBits (Finset.univ \ U)).map (fun b => !b) = List.ofFn (indicator U) := by
  simp only [zeroBits, List.map_ofFn, Function.comp_def]
  congr 1
  funext i
  simp [indicator]





theorem fullBitAlgorithmTrace_value {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S) :
    (fullBitAlgorithmTrace (nodeWires D) (nodeWires G)
      n s m d S D.root.val G.root.val).1 =
      (memoAlgorithm (d := d) (S := S) D G).map (fun x => List.ofFn x) := by
  simp only [fullBitAlgorithmTrace, fullBitAlgorithmWithCapTrace, falseMaskTrace_value,
    leastDegreeBitTrace_eq_memo D G hcard]
  cases hselect : memoLeastDegree (d := d) (S := S) D G with
  | none => simp [hselect, memoAlgorithm]
  | some k =>
      have hs := memoLeastDegree_spec D G d S k hcard hselect
      have hk : k < d + 1 := by
        have h := degreeCandidate_le D G k hs.1
        omega
      have hgreedy :
          (greedyRunBitTrace (nodeWires D) (nodeWires G) d (SparseBDD.cap n S)
            D.root.val G.root.val k s m (List.range n)
            (zeroBits (∅ : Finset (Fin n)))).1 =
            zeroBits (Finset.univ \ memoGreedySupport (d := d) (S := S) D G k) := by
        simpa [finRange_map_val, memoGreedySupport] using
          greedyRunBitTrace_value D G ⟨k, hk⟩ hcard (List.finRange n) Finset.univ ∅
      simp [hselect, memoAlgorithm, rangeTrace_value, mapBitTrace_value, hgreedy,
        invert_zeroBits]



theorem fullBitAlgorithmTrace_cost_le {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S) :
    (fullBitAlgorithmTrace (nodeWires D) (nodeWires G)
      n s m d S D.root.val G.root.val).2 ≤ fullBitAlgorithmCostBound n s m d S := by
  have hleast := leastDegreeBitTrace_cost_le (d := d) (S := S) D G
  simp only [fullBitAlgorithmTrace, fullBitAlgorithmWithCapTrace, falseMaskTrace_value,
    falseMaskTrace_cost]
  cases hselect : (leastDegreeBitTrace (nodeWires D) (nodeWires G)
      (zeroBits (∅ : Finset (Fin n))) d (SparseBDD.cap n S)
      D.root.val G.root.val s m).1 with
  | none =>
      dsimp only
      unfold fullBitAlgorithmCostBound
      omega
  | some k =>
      have hs := (leastDegreeBitTrace_spec D G hcard k).mp hselect
      have hk : k < d + 1 := by omega
      have hgreedy := greedyRunBitTrace_cost_le D G ⟨k, hk⟩ hcard
        (List.finRange n) Finset.univ ∅
      simp only [finRange_map_val, Finset.sdiff_self, List.length_finRange] at hgreedy
      let mask := (greedyRunBitTrace (nodeWires D) (nodeWires G) d (SparseBDD.cap n S)
        D.root.val G.root.val k s m (List.range n)
          (zeroBits (∅ : Finset (Fin n)))).1
      have hmap := mapBitTrace_cost_le (fun b : Bool => (!b, 1)) mask 1 (by simp)
      have hlen : mask.length = n := by
        dsimp only [mask]
        rw [greedyRunBitTrace_length, zeroBits_empty]
        simp
      rw [hlen] at hmap
      have hrange := rangeTrace_cost_le n
      simp only [rangeTrace_value]
      change n + 1 + _ + (rangeTrace n).2 + _ + (mapBitTrace _ mask).2 + 1 ≤ _
      unfold fullBitAlgorithmCostBound
      omega

theorem fullBitAlgorithmTrace_lightest {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (hlow : (lowPart (SparseBDD.diff D G) d).Nonempty)
    (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S) :
    ∃ x : SparseBDD.X n,
      (fullBitAlgorithmTrace (nodeWires D) (nodeWires G)
        n s m d S D.root.val G.root.val).1 = some (List.ofFn x) ∧
      SparseBDD.eval D x ≠ SparseBDD.eval G x ∧ weight x ≤ d ∧
      (∀ y : SparseBDD.X n, SparseBDD.eval D y ≠ SparseBDD.eval G y → weight x ≤ weight y) ∧
      (fullBitAlgorithmTrace (nodeWires D) (nodeWires G)
        n s m d S D.root.val G.root.val).2 ≤ fullBitAlgorithmCostBound n s m d S := by
  obtain ⟨x, hx, hdis, hweight, hminimum⟩ :=
    memoAlgorithm_returns_lightest_disagreement D G d S hlow hcard
  refine ⟨x, ?_, hdis, hweight, hminimum, fullBitAlgorithmTrace_cost_le D G hcard⟩
  rw [fullBitAlgorithmTrace_value D G hcard, hx]
  rfl

theorem fullBitAlgorithmTrace_none_iff {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (hcard : (lowPart (SparseBDD.diff D G) d).card ≤ S) :
    (fullBitAlgorithmTrace (nodeWires D) (nodeWires G)
      n s m d S D.root.val G.root.val).1 = none ↔
      ∀ x : SparseBDD.X n, weight x ≤ d → SparseBDD.eval D x = SparseBDD.eval G x := by
  constructor
  · intro hnone x hx
    by_contra hdis
    have hn := (diff_anf_eval_iff_disagreement D G x).mpr hdis
    obtain ⟨T, hT, hsub⟩ := eval_nonzero_contains_monomial (SparseBDD.diff D G) x hn
    have hcardT : T.card ≤ weight x := by
      simpa [weight] using Finset.card_le_card hsub
    have hlow : (lowPart (SparseBDD.diff D G) d).Nonempty :=
      ⟨T, Finset.mem_filter.mpr ⟨hT, by omega⟩⟩
    obtain ⟨y, hy, _, _, _, _⟩ := fullBitAlgorithmTrace_lightest D G hlow hcard
    rw [hnone] at hy
    contradiction
  · intro hno
    have hlow : ¬ (lowPart (SparseBDD.diff D G) d).Nonempty := by
      intro hl
      obtain ⟨x, _, hdis, hw, _⟩ :=
        memoAlgorithm_returns_lightest_disagreement D G d S hl hcard
      exact hdis (hno x hw)
    have hleast : memoLeastDegree (d := d) (S := S) D G = none := by
      cases h : memoLeastDegree (d := d) (S := S) D G with
      | none => rfl
      | some k =>
          have hc := (memoLeastDegree_isSome_iff D G d S hcard).mp ⟨k, h⟩
          exact (hlow hc).elim
    rw [fullBitAlgorithmTrace_value D G hcard]
    simp [memoAlgorithm, hleast]












end FbddLow.BinaryStorage




@[expose] public section

namespace FbddLow.BinaryStorage



theorem opBitNodeTrace_value {n s : ℕ} (op : SparseBDD.Op n s) :
    (opBitNodeTrace op).1 = nodeBits op := by
  cases op <;> simp [opBitNodeTrace, nodeBits, oneHotIndexTrace_value]

theorem opBitNodeTrace_cost_le {n s : ℕ} (op : SparseBDD.Op n s) :
    (opBitNodeTrace op).2 ≤ n + 2 * s + 1 := by
  cases op with
  | out b => simp [opBitNodeTrace]
  | test i l r =>
      have hi := i.isLt
      have hl := l.isLt
      have hr := r.isLt
      simp only [opBitNodeTrace, oneHotIndexTrace_cost]
      omega



theorem opsBitNodeTrace_value {n s : ℕ} (E : ArrayEncodedDag n s) :
    (opsBitNodeTrace E.opData.toList).1 = nodeWires E.toDag := by
  simp only [opsBitNodeTrace, mapBitTrace_value]
  apply List.ext_getElem
  · simp [nodeWires, E.opSize]
  · intro i h₁ h₂
    simp only [List.getElem_map, opBitNodeTrace_value, nodeWires, List.getElem_ofFn]
    rw [ArrayEncodedDag.toDag_op, ArrayEncodedDag.opData_getD_eq_get]
    simp

theorem opsBitNodeTrace_cost_le {n s : ℕ} (E : ArrayEncodedDag n s) :
    (opsBitNodeTrace E.opData.toList).2 ≤ s * (n + 2 * s + 2) := by
  have h := mapBitTrace_cost_le opBitNodeTrace E.opData.toList (n + 2 * s + 1) (by
    intro op hop
    exact opBitNodeTrace_cost_le op)
  simpa [opsBitNodeTrace, E.opSize, Nat.add_assoc] using h





theorem encodedAlgorithmTrace_cost_le {n s m d S : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) d).card ≤ S) :
    (encodedAlgorithmTrace E F d S).2 ≤
      s * (n + 2 * s + 2) + m * (n + 2 * m + 2) + s + m +
        fullBitAlgorithmCostBound n s m d S + 1 := by
  have hl := opsBitNodeTrace_cost_le E
  have hr := opsBitNodeTrace_cost_le F
  have ha := fullBitAlgorithmTrace_cost_le (d := d) (S := S) E.toDag F.toDag hcard
  change (fullBitAlgorithmTrace (nodeWires E.toDag) (nodeWires F.toDag)
    n s m d S E.root.val F.root.val).2 ≤ fullBitAlgorithmCostBound n s m d S at ha
  simp only [encodedAlgorithmTrace, opsBitNodeTrace_value]
  omega

theorem encodedAlgorithmTrace_lightest {n s m d S : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (hlow : (lowPart (SparseBDD.diff E.toDag F.toDag) d).Nonempty)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) d).card ≤ S) :
    ∃ x : SparseBDD.X n,
      (encodedAlgorithmTrace E F d S).1 = some (List.ofFn x) ∧
      SparseBDD.eval E.toDag x ≠ SparseBDD.eval F.toDag x ∧ weight x ≤ d ∧
      (∀ y : SparseBDD.X n, SparseBDD.eval E.toDag y ≠ SparseBDD.eval F.toDag y →
        weight x ≤ weight y) ∧
      (encodedAlgorithmTrace E F d S).2 ≤
        s * (n + 2 * s + 2) + m * (n + 2 * m + 2) + s + m +
          fullBitAlgorithmCostBound n s m d S + 1 := by
  obtain ⟨x, hx, hdis, hweight, hminimum, _⟩ :=
    fullBitAlgorithmTrace_lightest E.toDag F.toDag hlow hcard
  refine ⟨x, ?_, hdis, hweight, hminimum, encodedAlgorithmTrace_cost_le E F hcard⟩
  change (fullBitAlgorithmTrace (nodeWires E.toDag) (nodeWires F.toDag)
    n s m d S E.root.val F.root.val).1 = some (List.ofFn x) at hx
  simpa [encodedAlgorithmTrace, opsBitNodeTrace_value] using hx

theorem encodedAlgorithmTrace_none_iff {n s m d S : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) d).card ≤ S) :
    (encodedAlgorithmTrace E F d S).1 = none ↔
      ∀ x : SparseBDD.X n, weight x ≤ d →
        SparseBDD.eval E.toDag x = SparseBDD.eval F.toDag x := by
  have h := fullBitAlgorithmTrace_none_iff E.toDag F.toDag hcard
  change (fullBitAlgorithmTrace (nodeWires E.toDag) (nodeWires F.toDag)
    n s m d S E.root.val F.root.val).1 = none ↔
      ∀ x : SparseBDD.X n, weight x ≤ d →
        SparseBDD.eval E.toDag x = SparseBDD.eval F.toDag x at h
  simpa [encodedAlgorithmTrace, opsBitNodeTrace_value] using h










end FbddLow.BinaryStorage





@[expose] public section

namespace FbddLow.BinaryStorage

noncomputable section

open MvPolynomial



















theorem algorithmCostPoly_eval (n s m d S : ℕ) :
    eval (costValues n s m d S) algorithmCostPoly = fullBitAlgorithmCostBound n s m d S := by
  simp [algorithmCostPoly, costVar, costValues, boundedCostPoly, preparedCostPoly,
    buildCostPoly, cellCostPoly, diffCostPoly, fullBitAlgorithmCostBound,
    boundedDegreeBitCostBound, preparedQueryBitCostBound, bitBuildCostBound,
    cellBitCostBound, diffCellBitCostBound, SparseBDD.cap]



theorem encodedAlgorithmCostPoly_eval (n s m d S : ℕ) :
    eval (costValues n s m d S) encodedAlgorithmCostPoly =
      s * (n + 2 * s + 2) + m * (n + 2 * m + 2) + s + m +
        fullBitAlgorithmCostBound n s m d S + 1 := by
  have h := algorithmCostPoly_eval n s m d S
  dsimp only [costValues] at h
  simp [encodedAlgorithmCostPoly, costVar, costValues, h]

theorem encodedAlgorithmTrace_polynomial_bound {n s m d S : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) d).card ≤ S) :
    (encodedAlgorithmTrace E F d S).2 ≤
      eval (costValues n s m d S) encodedAlgorithmCostPoly := by
  rw [encodedAlgorithmCostPoly_eval]
  exact encodedAlgorithmTrace_cost_le E F hcard





end

end FbddLow.BinaryStorage




@[expose] public section

namespace FbddLow.BinaryStorage

open FbddLow.BinaryOps



theorem mulBitsTrace_value (a b : List Bool) :
    value (mulBitsTrace a b).1 = value a * value b := by
  induction b with
  | nil => simp [mulBitsTrace, value]
  | cons bit bs ih =>
      cases bit with
      | false =>
          simp [mulBitsTrace, value, bitValue, ih]
          ring
      | true =>
          have h := addTrace_value (max a.length (false :: (mulBitsTrace a bs).1).length)
            a (false :: (mulBitsTrace a bs).1) false (le_max_left _ _) (le_max_right _ _)
          simp only [mulBitsTrace, ↓reduceIte]
          rw [h]
          simp only [value, bitValue, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
          ring

theorem mulBitsTrace_length (a b : List Bool) :
    (mulBitsTrace a b).1.length ≤ a.length + 2 * b.length + 1 := by
  induction b with
  | nil => simp [mulBitsTrace]
  | cons bit bs ih =>
      cases bit with
      | false =>
          simp only [mulBitsTrace, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
      | true =>
          have h := addTrace_length (max a.length (false :: (mulBitsTrace a bs).1).length)
            a (false :: (mulBitsTrace a bs).1) false
          simp only [mulBitsTrace, ↓reduceIte, List.length_cons]
          simp only [List.length_cons] at h
          omega

theorem mulBitsTrace_cost_le (a b : List Bool) :
    (mulBitsTrace a b).2 ≤ (b.length + 1) * (10 * (a.length + 2 * b.length + 3) + 5) := by
  induction b with
  | nil => simp [mulBitsTrace]
  | cons bit bs ih =>
      have hlen := mulBitsTrace_length a bs
      cases bit with
      | false =>
          simp only [mulBitsTrace, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          nlinarith
      | true =>
          have hmax : max a.length (false :: (mulBitsTrace a bs).1).length ≤
              a.length + 2 * bs.length + 2 := by
            simp only [List.length_cons]
            omega
          simp only [List.length_cons] at hmax
          simp only [mulBitsTrace, ↓reduceIte, addTrace_cost, List.length_cons]
          nlinarith



theorem capBitsTrace_value (n S : ℕ) : value (capBitsTrace n S).1 = SparseBDD.cap n S := by
  have h := addTrace_value
    (max (mulBitsTrace n.bits (mulBitsTrace S.bits S.bits).1).1.length 1)
    (mulBitsTrace n.bits (mulBitsTrace S.bits S.bits).1).1 [true] false
    (le_max_left _ _) (by simp)
  simp only [capBitsTrace, modulusWireTrace_value, value, bitValue, Bool.false_eq_true,
    ↓reduceIte, Nat.zero_add, h, mulBitsTrace_value, value_bits]
  simp [SparseBDD.cap]
  ring

theorem capBitsTrace_length (n S : ℕ) : (capBitsTrace n S).1.length ≤ n + 6 * S + 6 := by
  have hn := bitsLength_le_value n
  have hs := bitsLength_le_value S
  have hsq := mulBitsTrace_length S.bits S.bits
  have hp := mulBitsTrace_length n.bits (mulBitsTrace S.bits S.bits).1
  have hadd := addTrace_length
    (max (mulBitsTrace n.bits (mulBitsTrace S.bits S.bits).1).1.length 1)
    (mulBitsTrace n.bits (mulBitsTrace S.bits S.bits).1).1 [true] false
  simp only [capBitsTrace, modulusWireTrace_value, List.length_cons]
  omega



theorem capBitsTrace_cost_le (n S : ℕ) : (capBitsTrace n S).2 ≤ capBitsCostBound n S := by
  have hn := bitsLength_le_value n
  have hs := bitsLength_le_value S
  have hsqLen := mulBitsTrace_length S.bits S.bits
  have hpLen := mulBitsTrace_length n.bits (mulBitsTrace S.bits S.bits).1
  have hsq := mulBitsTrace_cost_le S.bits S.bits
  have hprod := mulBitsTrace_cost_le n.bits (mulBitsTrace S.bits S.bits).1
  have hsq' : (mulBitsTrace S.bits S.bits).2 ≤
      (S + 1) * (10 * (n + 6 * S + 10) + 5) := by
    calc
      _ ≤ (S.bits.length + 1) * (10 * (S.bits.length + 2 * S.bits.length + 3) + 5) := hsq
      _ ≤ _ := by
        apply Nat.mul_le_mul <;> omega
  have hprod' : (mulBitsTrace n.bits (mulBitsTrace S.bits S.bits).1).2 ≤
      (3 * S + 2) * (10 * (n + 6 * S + 10) + 5) := by
    calc
      _ ≤ ((mulBitsTrace S.bits S.bits).1.length + 1) *
          (10 * (n.bits.length + 2 * (mulBitsTrace S.bits S.bits).1.length + 3) + 5) := hprod
      _ ≤ _ := by
        apply Nat.mul_le_mul <;> omega
  have hmax : max (mulBitsTrace n.bits (mulBitsTrace S.bits S.bits).1).1.length 1 ≤
      n + 6 * S + 10 := by omega
  have hnb := modulusWireTrace_cost_le n
  have hsb := modulusWireTrace_cost_le S
  simp only [capBitsTrace, modulusWireTrace_value, addTrace_cost]
  unfold capBitsCostBound
  omega



theorem unaryLengthTrace_value (bits : List Bool) :
    (unaryLengthTrace bits).1 = bits.length := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp [unaryLengthTrace, ih]

theorem unaryLengthTrace_cost_le (bits : List Bool) :
    (unaryLengthTrace bits).2 ≤ (bits.length + 1) ^ 2 := by
  induction bits with
  | nil => simp [unaryLengthTrace]
  | cons b bs ih =>
      simp only [unaryLengthTrace, unaryLengthTrace_value, List.length_cons]
      nlinarith



theorem capValueTrace_value (n S : ℕ) : (capValueTrace n S).1 = SparseBDD.cap n S := by
  simp only [capValueTrace, unaryLengthTrace_value, bitsToIndexTrace_value, capBitsTrace_value,
    List.length_tail, oneHotIndex_length]
  omega

theorem capValueTrace_cost_le (n S : ℕ) :
    (capValueTrace n S).2 ≤ capBitsCostBound n S +
      4 * (n + 6 * S + 7) * (SparseBDD.cap n S + 1) +
      (SparseBDD.cap n S + 1) ^ 2 + 1 := by
  have hb := capBitsTrace_cost_le n S
  have hi := bitsToIndexTrace_cost_le (capBitsTrace n S).1
  have hl := capBitsTrace_length n S
  rw [capBitsTrace_value] at hi
  have hi' : (bitsToIndexTrace (capBitsTrace n S).1).2 ≤
      4 * (n + 6 * S + 7) * (SparseBDD.cap n S + 1) := by
    calc
      _ ≤ 4 * ((capBitsTrace n S).1.length + 1) * (SparseBDD.cap n S + 1) := hi
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_left
        omega
  have hc := unaryLengthTrace_cost_le (bitsToIndexTrace (capBitsTrace n S).1).1.tail
  have hlen : (bitsToIndexTrace (capBitsTrace n S).1).1.tail.length = SparseBDD.cap n S := by
    simp only [bitsToIndexTrace_value, capBitsTrace_value, List.length_tail, oneHotIndex_length]
    omega
  rw [hlen] at hc
  dsimp only [capValueTrace]
  omega



theorem capAwareEncodedTrace_value {n s m : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m) (d S : ℕ) :
    (capAwareEncodedTrace E F d S).1 = (encodedAlgorithmTrace E F d S).1 := by
  simp [capAwareEncodedTrace, encodedAlgorithmTrace, capValueTrace_value, fullBitAlgorithmTrace]

theorem capAwareEncodedTrace_cost_eq {n s m : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m) (d S : ℕ) :
    (capAwareEncodedTrace E F d S).2 =
      (capValueTrace n S).2 + (encodedAlgorithmTrace E F d S).2 + 1 := by
  simp only [capAwareEncodedTrace, encodedAlgorithmTrace, capValueTrace_value,
    fullBitAlgorithmTrace]
  omega

theorem capAwareEncodedTrace_lightest {n s m d S : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (hlow : (lowPart (SparseBDD.diff E.toDag F.toDag) d).Nonempty)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) d).card ≤ S) :
    ∃ x : SparseBDD.X n,
      (capAwareEncodedTrace E F d S).1 = some (List.ofFn x) ∧
      SparseBDD.eval E.toDag x ≠ SparseBDD.eval F.toDag x ∧ weight x ≤ d ∧
      ∀ y : SparseBDD.X n, SparseBDD.eval E.toDag y ≠ SparseBDD.eval F.toDag y →
        weight x ≤ weight y := by
  obtain ⟨x, hx, hdis, hweight, hminimum, _⟩ :=
    encodedAlgorithmTrace_lightest E F hlow hcard
  exact ⟨x, by simpa [capAwareEncodedTrace_value] using hx, hdis, hweight, hminimum⟩

theorem capAwareEncodedTrace_none_iff {n s m d S : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) d).card ≤ S) :
    (capAwareEncodedTrace E F d S).1 = none ↔
      ∀ x : SparseBDD.X n, weight x ≤ d →
        SparseBDD.eval E.toDag x = SparseBDD.eval F.toDag x := by
  rw [capAwareEncodedTrace_value]
  exact encodedAlgorithmTrace_none_iff E F hcard

theorem capAwareEncodedTrace_cost_le {n s m d S : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) d).card ≤ S) :
    (capAwareEncodedTrace E F d S).2 ≤
      (capBitsCostBound n S + 4 * (n + 6 * S + 7) * (SparseBDD.cap n S + 1) +
        (SparseBDD.cap n S + 1) ^ 2 + 1) +
      MvPolynomial.eval (costValues n s m d S) encodedAlgorithmCostPoly + 1 := by
  rw [capAwareEncodedTrace_cost_eq]
  exact Nat.add_le_add_right
    (Nat.add_le_add (capValueTrace_cost_le n S)
      (encodedAlgorithmTrace_polynomial_bound E F hcard)) 1

noncomputable section





theorem capAwareCostPoly_eval (n s m d S : ℕ) :
    MvPolynomial.eval (costValues n s m d S) capAwareCostPoly =
      (capBitsCostBound n S + 4 * (n + 6 * S + 7) * (SparseBDD.cap n S + 1) +
        (SparseBDD.cap n S + 1) ^ 2 + 1) +
      MvPolynomial.eval (costValues n s m d S) encodedAlgorithmCostPoly + 1 := by
  simp [capAwareCostPoly, capBitsCostPoly, capBitsCostBound, costVar, costValues, SparseBDD.cap]

theorem capAwareEncodedTrace_polynomial_bound {n s m d S : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) d).card ≤ S) :
    (capAwareEncodedTrace E F d S).2 ≤
      MvPolynomial.eval (costValues n s m d S) capAwareCostPoly := by
  rw [capAwareCostPoly_eval]
  exact capAwareEncodedTrace_cost_le E F hcard

end


















end FbddLow.BinaryStorage






@[expose] public section

namespace FbddLow.BinaryStorage

/-- A natural-coefficient multivariate polynomial is monotone in each input. -/
theorem evalNatPoly_mono {σ : Type} (p : MvPolynomial σ ℕ) (f g : σ → ℕ)
    (h : ∀ i, f i ≤ g i) : MvPolynomial.eval f p ≤ MvPolynomial.eval g p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [MvPolynomial.eval_add] using Nat.add_le_add hp hq
  | mul_X p i hp =>
      simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using Nat.mul_le_mul hp (h i)

/-- The fixed-width payload for a nonempty rooted DAG contains at least one
bit per declared variable and at least one bit per node. -/
theorem flatDag_size_bounds {n s : ℕ} (E : ArrayEncodedDag n s) :
    n ≤ (flattenDagBits (encodeDagBits E)).length ∧
      s ≤ (flattenDagBits (encodeDagBits E)).length := by
  rw [flatEncodedDagBits_length]
  have hs : 1 ≤ s := by
    have hr := E.root.isLt
    omega
  constructor
  · calc
      n ≤ 2 * n + 2 * s + 3 := by omega
      _ = 1 * (2 * n + 2 * s + 3) := by simp
      _ ≤ s * (2 * n + 2 * s + 3) := Nat.mul_le_mul_right _ hs
  · calc
      s = s * 1 := by simp
      _ ≤ s * (2 * n + 2 * s + 3) := Nat.mul_le_mul_left _ (by omega)

/-- The already established algorithm trace bound is polynomial in the two
explicit payload lengths and the numerical parameters d and S. This is a
bound on the trace count; it does not assert a complete machine simulation. -/
theorem capAwareEncodedTrace_input_bound {n s m d S : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) d).card ≤ S) :
    let T := (flattenDagBits (encodeDagBits E)).length +
      (flattenDagBits (encodeDagBits F)).length + d + S
    (capAwareEncodedTrace E F d S).2 ≤
      MvPolynomial.eval (fun _ => T) capAwareCostPoly := by
  dsimp only
  let T := (flattenDagBits (encodeDagBits E)).length +
    (flattenDagBits (encodeDagBits F)).length + d + S
  have hE := flatDag_size_bounds E
  have hF := flatDag_size_bounds F
  have hb : ∀ i, costValues n s m d S i ≤ (fun _ => T) i := by
    intro i
    fin_cases i <;> simp [costValues, T] <;> omega
  exact le_trans (capAwareEncodedTrace_polynomial_bound E F hcard)
    (evalNatPoly_mono capAwareCostPoly _ _ hb)



theorem evalNatPoly_diagonal (p : CostPoly) (t : ℕ) :
    Polynomial.eval t (MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) p) =
      MvPolynomial.eval (fun _ => t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem capAwareEncodedTrace_univariate_bound {n s m d S : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) d).card ≤ S) :
    let T := (flattenDagBits (encodeDagBits E)).length +
      (flattenDagBits (encodeDagBits F)).length + d + S
    (capAwareEncodedTrace E F d S).2 ≤ Polynomial.eval T capAwareUnivariateCost := by
  dsimp only
  rw [capAwareUnivariateCost, evalNatPoly_diagonal]
  exact capAwareEncodedTrace_input_bound E F hcard







end FbddLow.BinaryStorage




@[expose] public section

namespace FbddLow.BinaryStorage

open FbddLow.BinaryOps



theorem selectSmallerBitsTrace_value (a b : List Bool) :
    value (selectSmallerBitsTrace a b).1 = min (value a) (value b) := by
  have hc := (compareTrace_correct (max a.length b.length) a b
    (Nat.le_max_left _ _) (Nat.le_max_right _ _)).1
  by_cases h : (compareTrace (max a.length b.length) a b).lt = true
  · have hab : value a ≤ value b := Nat.le_of_lt (hc.mp h)
    simp [selectSmallerBitsTrace, h, Nat.min_eq_left hab]
  · have hba : value b ≤ value a := by
      have hn : ¬ value a < value b := fun hlt => h (hc.mpr hlt)
      omega
    simp [selectSmallerBitsTrace, h, Nat.min_eq_right hba]

theorem selectSmallerBitsTrace_length (a b : List Bool) :
    (selectSmallerBitsTrace a b).1.length ≤ max a.length b.length := by
  by_cases h : (compareTrace (max a.length b.length) a b).lt = true
  · simpa [selectSmallerBitsTrace, h] using Nat.le_max_left a.length b.length
  · simpa [selectSmallerBitsTrace, h] using Nat.le_max_right a.length b.length

theorem selectSmallerBitsTrace_cost (a b : List Bool) :
    (selectSmallerBitsTrace a b).2 =
      1 + 8 * max a.length b.length + 4 * (a.length + b.length + 1) + 2 := by
  simp [selectSmallerBitsTrace, compareTrace_cost]



theorem thresholdValueTrace_value (n : ℕ) (dBits : List Bool) :
    (thresholdValueTrace n dBits).1 = min (value dBits) n := by
  simp only [thresholdValueTrace, unaryLengthTrace_value, bitsToIndexTrace_value,
    List.length_tail, oneHotIndex_length, selectSmallerBitsTrace_value,
    modulusWireTrace_value, value_bits]
  omega

/-- The normalization counter is quadratic in an upper bound on the bit input
length and on n, even if the binary number itself is enormous. -/
theorem thresholdValueTrace_cost_le (n T : ℕ) (dBits : List Bool)
    (hn : n ≤ T) (hd : dBits.length ≤ T) :
    (thresholdValueTrace n dBits).2 ≤ 30 * (T + 1) ^ 2 := by
  let nBits := (modulusWireTrace n).1
  let chosen := (selectSmallerBitsTrace dBits nBits).1
  have hnb : nBits.length ≤ T := by
    dsimp [nBits]
    rw [modulusWireTrace_value]
    exact (bitsLength_le_value n).trans hn
  have hmax : max dBits.length nBits.length ≤ T := max_le hd hnb
  have hchosenLen : chosen.length ≤ T :=
    (selectSmallerBitsTrace_length dBits nBits).trans hmax
  have hchosenVal : value chosen ≤ T := by
    dsimp [chosen, nBits]
    rw [selectSmallerBitsTrace_value, modulusWireTrace_value, value_bits]
    exact (Nat.min_le_right _ _).trans hn
  have hnbCost := modulusWireTrace_cost_le n
  have hprod : (n + 1) * (n + 2) ≤ (T + 1) * (T + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hselect := selectSmallerBitsTrace_cost dBits nBits
  have hindex := bitsToIndexTrace_cost_le chosen
  have hindexBound : (bitsToIndexTrace chosen).2 ≤ 4 * (T + 1) * (T + 1) := by
    apply le_trans hindex
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
  have hcount := unaryLengthTrace_cost_le (bitsToIndexTrace chosen).1.tail
  have hcountLen : (bitsToIndexTrace chosen).1.tail.length = value chosen := by
    simp only [bitsToIndexTrace_value, List.length_tail, oneHotIndex_length]
    omega
  rw [hcountLen] at hcount
  have hsquare : (value chosen + 1) ^ 2 ≤ (T + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  dsimp only [thresholdValueTrace]
  change (modulusWireTrace n).2 + (selectSmallerBitsTrace dBits nBits).2 +
    (bitsToIndexTrace chosen).2 +
    (unaryLengthTrace (bitsToIndexTrace chosen).1.tail).2 + 1 ≤ _
  nlinarith





end FbddLow.BinaryStorage




@[expose] public section

namespace FbddLow.BinaryStorage

/-- Every reported result is a globally minimum-weight disagreement, rather
than only a witness minimal within the bounded search. -/
theorem decoded_result_is_lightest {n s m d S : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) d).card ≤ S)
    (w : List Bool) (hout : (capAwareEncodedTrace E F d S).1 = some w) :
    ∃ x : SparseBDD.X n, w = List.ofFn x ∧
      SparseBDD.eval E.toDag x ≠ SparseBDD.eval F.toDag x ∧ weight x ≤ d ∧
      ∀ y : SparseBDD.X n, SparseBDD.eval E.toDag y ≠ SparseBDD.eval F.toDag y →
        weight x ≤ weight y := by
  have hnot : ¬ ∀ x : SparseBDD.X n, weight x ≤ d →
      SparseBDD.eval E.toDag x = SparseBDD.eval F.toDag x := by
    intro hall
    have hnone := (capAwareEncodedTrace_none_iff E F hcard).2 hall
    rw [hout] at hnone
    contradiction
  push Not at hnot
  obtain ⟨x, hx, hdis⟩ := hnot
  have hn := (diff_anf_eval_iff_disagreement E.toDag F.toDag x).mpr hdis
  obtain ⟨T, hT, hsub⟩ := eval_nonzero_contains_monomial (SparseBDD.diff E.toDag F.toDag) x hn
  have hcardT : T.card ≤ weight x := by
    simpa [weight] using Finset.card_le_card hsub
  have hlow : (lowPart (SparseBDD.diff E.toDag F.toDag) d).Nonempty :=
    ⟨T, Finset.mem_filter.mpr ⟨hT, by omega⟩⟩
  obtain ⟨y, hy, hyDis, hyWeight, hyMin⟩ :=
    capAwareEncodedTrace_lightest E F hlow hcard
  rw [hout] at hy
  exact ⟨y, Option.some.inj hy, hyDis, hyWeight, hyMin⟩

/-- Correctness and explicit operation-count bound for the executable search,
starting from decoded, certified DAG arrays. The trace bound is not yet a
formal simulation of every machine instruction or of input decoding. -/
theorem decoded_low_sparse_lightest_witness {n s m d S : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) d).card ≤ S) :
    ((capAwareEncodedTrace E F d S).1 = none ↔
      ∀ x : SparseBDD.X n, weight x ≤ d →
        SparseBDD.eval E.toDag x = SparseBDD.eval F.toDag x) ∧
    (∀ w, (capAwareEncodedTrace E F d S).1 = some w →
      ∃ x : SparseBDD.X n, w = List.ofFn x ∧
        SparseBDD.eval E.toDag x ≠ SparseBDD.eval F.toDag x ∧ weight x ≤ d ∧
        (∀ y : SparseBDD.X n,
          SparseBDD.eval E.toDag y ≠ SparseBDD.eval F.toDag y → weight x ≤ weight y)) ∧
    (let T := (flattenDagBits (encodeDagBits E)).length +
        (flattenDagBits (encodeDagBits F)).length + d + S;
      (capAwareEncodedTrace E F d S).2 ≤
        Polynomial.eval T capAwareUnivariateCost) := by
  exact ⟨capAwareEncodedTrace_none_iff E F hcard,
    decoded_result_is_lightest E F hcard,
    capAwareEncodedTrace_univariate_bound E F hcard⟩




end FbddLow.BinaryStorage





@[expose] public section

namespace FbddLow.BinaryStorage



/-- The raw implementation is exactly the established cap-aware calculation
when the certified arrays are projected to their runtime root/operation data. -/
theorem rawCapAwareEncodedTrace_toRaw_eq {n s m : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m) (d S : ℕ) :
    rawCapAwareEncodedTrace E.toRaw F.toRaw d S = capAwareEncodedTrace E F d S := rfl

/-- Correctness and global minimum-weight witness result for the raw runtime
on certified arrays.  The result is inherited from the decoded-array theorem;
`hcard` is the certificate that the bounded candidate set covers the search.
The trace count is the project’s explicit abstract operation count, not a
simulation of a standard bit-machine instruction count. -/
theorem rawDecoded_low_sparse_lightest_witness {n s m d S : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) d).card ≤ S) :
    ((rawCapAwareEncodedTrace E.toRaw F.toRaw d S).1 = none ↔
      ∀ x : SparseBDD.X n, weight x ≤ d →
        SparseBDD.eval E.toDag x = SparseBDD.eval F.toDag x) ∧
    (∀ w, (rawCapAwareEncodedTrace E.toRaw F.toRaw d S).1 = some w →
      ∃ x : SparseBDD.X n, w = List.ofFn x ∧
        SparseBDD.eval E.toDag x ≠ SparseBDD.eval F.toDag x ∧ weight x ≤ d ∧
        (∀ y : SparseBDD.X n,
          SparseBDD.eval E.toDag y ≠ SparseBDD.eval F.toDag y → weight x ≤ weight y)) ∧
    (let T := (flattenDagBits (encodeDagBits E)).length +
        (flattenDagBits (encodeDagBits F)).length + d + S;
      (rawCapAwareEncodedTrace E.toRaw F.toRaw d S).2 ≤
        Polynomial.eval T capAwareUnivariateCost) := by
  simpa only [rawCapAwareEncodedTrace_toRaw_eq] using
    decoded_low_sparse_lightest_witness E F hcard







end FbddLow.BinaryStorage

end





@[expose] public section

namespace FbddLow



theorem decodeFlatDagRawTrace_fst {n s : ℕ} (flat : List Bool) :
    (decodeFlatDagRawTrace (n := n) (s := s) flat).1 =
      (decodeFlatDagBits (n := n) (s := s) flat).map ArrayEncodedDag.toRaw := by
  simp only [decodeFlatDagRawTrace, decodeFlatDagBits]
  have hp := unflattenDagBitsTrace_fst (n := n) (s := s) flat
  cases h : (unflattenDagBitsTrace (n := n) (s := s) flat).1 with
  | none => simp [h, ← hp]
  | some bits => simp [h, ← hp, decodeDagRawTrace_matches]

theorem decodeFlatDagRawTrace_encode {n s : ℕ} (E : ArrayEncodedDag n s) :
    (decodeFlatDagRawTrace (flattenDagBits (encodeDagBits E))).1 = some E.toRaw := by
  rw [decodeFlatDagRawTrace_fst, decodeFlatDagBits_encode]
  rfl

theorem decodeFlatDagRawTrace_encode_cost {n s : ℕ} (E : ArrayEncodedDag n s) :
    let L := (flattenDagBits (encodeDagBits E)).length
    (decodeFlatDagRawTrace (n := n) (s := s) (flattenDagBits (encodeDagBits E))).2 ≤
      ((s + 1) * 16 * (L + 1) + 6 * (L + 1) + 2 * s) +
      (3 + ((3 * s + 13) * s + 2) + (s * (bitNodeDecodeCost n s + 3) + 1) +
        (2 * s + 1) + (s * (64 * n + 32 * s + 130) + 3)) + 1 := by
  dsimp only
  let flat := flattenDagBits (encodeDagBits E)
  have hp : (unflattenDagBitsTrace (n := n) (s := s) flat).1 =
      some (encodeDagBits E) := by
    rw [unflattenDagBitsTrace_fst]
    exact unflattenEncodeDagBits E
  have hpc := unflattenDagBitsTrace_cost_le (n := n) (s := s) flat
  have hdc := decodeDagRawTrace_cost_le (encodeDagBits E)
  have hroot : (encodeDagBits E).rootBits.size = s := encodeDagBits_rootSize E
  have hop : (encodeDagBits E).opBits.size = s := encodeDagBits_opSize E
  have hlive : (encodeDagBits E).liveBits.size = s := encodeDagBits_liveSize E
  simp only [hroot, hop, hlive] at hdc
  change (decodeFlatDagRawTrace (n := n) (s := s) flat).2 ≤ _
  simp only [decodeFlatDagRawTrace, hp]
  dsimp [flat] at hpc ⊢
  omega



theorem flatRawWitnessTrace_encode_result {n s m d S : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m) :
    (flatRawWitnessTrace (n := n) (s := s) (m := m)
      (flattenDagBits (encodeDagBits E)) (flattenDagBits (encodeDagBits F)) d S).1 =
      some (BinaryStorage.rawCapAwareEncodedTrace E.toRaw F.toRaw d S).1 := by
  simp [flatRawWitnessTrace, decodeFlatDagRawTrace_encode]

theorem canonicalRawDecoder_cubic_bound {n s T : ℕ} (E : ArrayEncodedDag n s)
    (hn : n ≤ T) (hs : s ≤ T)
    (hl : (flattenDagBits (encodeDagBits E)).length ≤ T) :
    (decodeFlatDagRawTrace (n := n) (s := s)
      (flattenDagBits (encodeDagBits E))).2 ≤ 100 * (T + 1) ^ 3 := by
  have h := decodeFlatDagRawTrace_encode_cost E
  dsimp only at h
  simp only [bitNodeDecodeCost] at h
  have hsn : s * n ≤ T * T := Nat.mul_le_mul hs hn
  have hss : s * s ≤ T * T := Nat.mul_le_mul hs hs
  have hsnn : s * n * n ≤ T * T * T := Nat.mul_le_mul hsn hn
  have hsss : s * s * s ≤ T * T * T := Nat.mul_le_mul hss hs
  have hsl : s * (flattenDagBits (encodeDagBits E)).length ≤ T * T :=
    Nat.mul_le_mul hs hl
  nlinarith

/-- A Finset-free runtime path returns a global minimum-weight disagreement,
with a polynomial bound in the explicit trace model. The counter does not yet
simulate a standard bit machine; `d` and `S` are numerical parameters. -/
theorem flat_sparse_witness_raw_trace {n s m d S : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) d).card ≤ S) :
    let a := flattenDagBits (encodeDagBits E)
    let b := flattenDagBits (encodeDagBits F)
    let T := a.length + b.length + d + S
    (flatRawWitnessTrace (n := n) (s := s) (m := m) a b d S).1 =
        some (BinaryStorage.rawCapAwareEncodedTrace E.toRaw F.toRaw d S).1 ∧
    ((BinaryStorage.rawCapAwareEncodedTrace E.toRaw F.toRaw d S).1 = none ↔
      ∀ x : SparseBDD.X n, weight x ≤ d →
        SparseBDD.eval E.toDag x = SparseBDD.eval F.toDag x) ∧
    (∀ w, (BinaryStorage.rawCapAwareEncodedTrace E.toRaw F.toRaw d S).1 = some w →
      ∃ x : SparseBDD.X n, w = List.ofFn x ∧
        SparseBDD.eval E.toDag x ≠ SparseBDD.eval F.toDag x ∧
        weight x ≤ d ∧
        ∀ y : SparseBDD.X n,
          SparseBDD.eval E.toDag y ≠ SparseBDD.eval F.toDag y →
            weight x ≤ weight y) ∧
    (flatRawWitnessTrace (n := n) (s := s) (m := m) a b d S).2 ≤
      200 * (T + 1) ^ 3 + Polynomial.eval T BinaryStorage.capAwareUnivariateCost + 2 := by
  dsimp only
  refine ⟨flatRawWitnessTrace_encode_result E F,
    (BinaryStorage.rawDecoded_low_sparse_lightest_witness E F hcard).1,
    (BinaryStorage.rawDecoded_low_sparse_lightest_witness E F hcard).2.1, ?_⟩
  let a := flattenDagBits (encodeDagBits E)
  let b := flattenDagBits (encodeDagBits F)
  let T := a.length + b.length + d + S
  have he := BinaryStorage.flatDag_size_bounds E
  have hf := BinaryStorage.flatDag_size_bounds F
  have hn : n ≤ T := by dsimp [T, a, b]; omega
  have hs : s ≤ T := by dsimp [T, a, b]; omega
  have hm : m ≤ T := by dsimp [T, a, b]; omega
  have hla : a.length ≤ T := by dsimp [T]; omega
  have hlb : b.length ≤ T := by dsimp [T]; omega
  have ha := canonicalRawDecoder_cubic_bound E hn hs hla
  have hb := canonicalRawDecoder_cubic_bound F hn hm hlb
  have hc := (BinaryStorage.rawDecoded_low_sparse_lightest_witness E F hcard).2.2
  change (flatRawWitnessTrace (n := n) (s := s) (m := m) a b d S).2 ≤ _
  dsimp [a, b]
  simp only [flatRawWitnessTrace, decodeFlatDagRawTrace_encode]
  dsimp [T, a, b] at ha hb hc ⊢
  omega





end FbddLow




@[expose] public section

namespace FbddLow

/-- No Boolean monomial on n variables has degree greater than n. -/
theorem lowPart_min_dimension {n : ℕ} (A : SparseBDD.Support n) (d : ℕ) :
    lowPart A (min d n) = lowPart A d := by
  ext T
  have hc : T.card ≤ n := by simpa using Finset.card_le_univ T
  simp only [lowPart, Finset.mem_filter, le_min_iff, hc, and_true]

/-- No Boolean assignment on n variables has weight greater than n. -/
theorem weight_le_dimension {n : ℕ} (x : SparseBDD.X n) : weight x ≤ n := by
  simpa [weight] using Finset.card_le_univ (ones x)

theorem weight_le_min_dimension_iff {n : ℕ} (x : SparseBDD.X n) (d : ℕ) :
    weight x ≤ min d n ↔ weight x ≤ d := by
  have hx := weight_le_dimension x
  omega



/-- Capping the threshold preserves the minimum-witness specification and
removes its numerical magnitude from the explicit polynomial trace bound.
This trace count is not a standard bit-machine simulation; the sparsity
parameter S is still numerical. -/
theorem flat_sparse_witness_clamped_raw_trace {n s m d S : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) d).card ≤ S) :
    let a := flattenDagBits (encodeDagBits E)
    let b := flattenDagBits (encodeDagBits F)
    let T := a.length + b.length + S
    ((flatRawWitnessClampedTrace (n := n) (s := s) (m := m) a b d S).1 = some none ↔
      ∀ x : SparseBDD.X n, weight x ≤ d →
        SparseBDD.eval E.toDag x = SparseBDD.eval F.toDag x) ∧
    (∀ w, (flatRawWitnessClampedTrace (n := n) (s := s) (m := m) a b d S).1 = some (some w) →
      ∃ x : SparseBDD.X n, w = List.ofFn x ∧
        SparseBDD.eval E.toDag x ≠ SparseBDD.eval F.toDag x ∧
        weight x ≤ d ∧
        ∀ y : SparseBDD.X n,
          SparseBDD.eval E.toDag y ≠ SparseBDD.eval F.toDag y →
            weight x ≤ weight y) ∧
    (flatRawWitnessClampedTrace (n := n) (s := s) (m := m) a b d S).2 ≤
      200 * (2 * T + 1) ^ 3 +
        Polynomial.eval (2 * T) BinaryStorage.capAwareUnivariateCost + 2 := by
  dsimp only
  have hcard' : (lowPart (SparseBDD.diff E.toDag F.toDag) (min d n)).card ≤ S := by
    simpa only [lowPart_min_dimension] using hcard
  have h := flat_sparse_witness_raw_trace (d := min d n) E F hcard'
  dsimp only at h
  rcases h with ⟨hresult, hnone, hsome, hcost⟩
  let a := flattenDagBits (encodeDagBits E)
  let b := flattenDagBits (encodeDagBits F)
  let T := a.length + b.length + S
  let T' := a.length + b.length + min d n + S
  have hn := (BinaryStorage.flatDag_size_bounds E).1
  have hT : T' ≤ 2 * T := by dsimp [T, T', a, b]; omega
  have hcube : (T' + 1) ^ 3 ≤ (2 * T + 1) ^ 3 := by
    apply Nat.pow_le_pow_left
    omega
  have hpoly : Polynomial.eval T' BinaryStorage.capAwareUnivariateCost ≤
      Polynomial.eval (2 * T) BinaryStorage.capAwareUnivariateCost := by
    unfold BinaryStorage.capAwareUnivariateCost
    rw [BinaryStorage.evalNatPoly_diagonal, BinaryStorage.evalNatPoly_diagonal]
    exact BinaryStorage.evalNatPoly_mono _ _ _ (fun _ => hT)
  change _ ∧ _ ∧ (flatRawWitnessClampedTrace (n := n) (s := s) (m := m) a b d S).2 ≤ _
  have hresult' : (flatRawWitnessClampedTrace (n := n) (s := s) (m := m) a b d S).1 =
      some (BinaryStorage.rawCapAwareEncodedTrace E.toRaw F.toRaw (min d n) S).1 := by
    simpa [flatRawWitnessClampedTrace, a, b] using hresult
  constructor
  · rw [hresult']
    simp only [Option.some.injEq, hnone]
    constructor <;> intro hh x hx <;> apply hh x
    · exact (weight_le_min_dimension_iff x d).mpr hx
    · exact (weight_le_min_dimension_iff x d).mp hx
  constructor
  · intro w hw
    rw [hresult'] at hw
    have hw' := Option.some.inj hw
    obtain ⟨x, hx, hdis, hweight, hminimum⟩ := hsome w hw'
    exact ⟨x, hx, hdis, (weight_le_min_dimension_iff x d).mp hweight, hminimum⟩
  · change (flatRawWitnessTrace (n := n) (s := s) (m := m) a b (min d n) S).2 ≤ _
    change (flatRawWitnessTrace (n := n) (s := s) (m := m) a b (min d n) S).2 ≤
      200 * (2 * T + 1) ^ 3 + Polynomial.eval (2 * T) BinaryStorage.capAwareUnivariateCost + 2
    change (flatRawWitnessTrace (n := n) (s := s) (m := m) a b (min d n) S).2 ≤
      200 * (T' + 1) ^ 3 + Polynomial.eval T' BinaryStorage.capAwareUnivariateCost + 2 at hcost
    omega





end FbddLow




@[expose] public section

namespace FbddLow

open FbddLow.BinaryOps



theorem flatRawWitnessBitsThresholdTrace_fst {n s m : ℕ}
    (left right dBits : List Bool) (S : ℕ) :
    (flatRawWitnessBitsThresholdTrace (n := n) (s := s) (m := m)
      left right dBits S).1 =
    (flatRawWitnessClampedTrace (n := n) (s := s) (m := m)
      left right (value dBits) S).1 := by
  simp [flatRawWitnessBitsThresholdTrace, flatRawWitnessClampedTrace,
    BinaryStorage.thresholdValueTrace_value]

/-- A binary threshold of arbitrary magnitude is normalized before the
minimum-witness search. The bound still uses the numerical sparsity parameter
S and the explicit trace model; it is not a machine-simulation theorem. -/
theorem flat_sparse_witness_bits_threshold_trace {n s m S : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m) (dBits : List Bool)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) (value dBits)).card ≤ S) :
    let a := flattenDagBits (encodeDagBits E)
    let b := flattenDagBits (encodeDagBits F)
    let T := a.length + b.length + S + dBits.length
    ((flatRawWitnessBitsThresholdTrace (n := n) (s := s) (m := m) a b dBits S).1 = some none ↔
      ∀ x : SparseBDD.X n, weight x ≤ value dBits →
        SparseBDD.eval E.toDag x = SparseBDD.eval F.toDag x) ∧
    (∀ w, (flatRawWitnessBitsThresholdTrace (n := n) (s := s) (m := m) a b dBits S).1 = some (some w) →
      ∃ x : SparseBDD.X n, w = List.ofFn x ∧
        SparseBDD.eval E.toDag x ≠ SparseBDD.eval F.toDag x ∧
        weight x ≤ value dBits ∧
        ∀ y : SparseBDD.X n,
          SparseBDD.eval E.toDag y ≠ SparseBDD.eval F.toDag y →
            weight x ≤ weight y) ∧
    (flatRawWitnessBitsThresholdTrace (n := n) (s := s) (m := m) a b dBits S).2 ≤
      200 * (2 * T + 1) ^ 3 +
        Polynomial.eval (2 * T) BinaryStorage.capAwareUnivariateCost +
        30 * (T + 1) ^ 2 + 3 := by
  dsimp only
  have h := flat_sparse_witness_clamped_raw_trace (d := value dBits) E F hcard
  dsimp only at h
  rcases h with ⟨hnone, hsome, hcost⟩
  let a := flattenDagBits (encodeDagBits E)
  let b := flattenDagBits (encodeDagBits F)
  let T₀ := a.length + b.length + S
  let T := a.length + b.length + S + dBits.length
  have hT : T₀ ≤ T := by dsimp [T₀, T]; omega
  have hn : n ≤ T := by
    have he := (BinaryStorage.flatDag_size_bounds E).1
    dsimp [T, a, b]
    omega
  have hd : dBits.length ≤ T := by dsimp [T]; omega
  have hnormalize := BinaryStorage.thresholdValueTrace_cost_le n T dBits hn hd
  have hcube : (2 * T₀ + 1) ^ 3 ≤ (2 * T + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  have hpoly : Polynomial.eval (2 * T₀) BinaryStorage.capAwareUnivariateCost ≤
      Polynomial.eval (2 * T) BinaryStorage.capAwareUnivariateCost := by
    unfold BinaryStorage.capAwareUnivariateCost
    rw [BinaryStorage.evalNatPoly_diagonal, BinaryStorage.evalNatPoly_diagonal]
    exact BinaryStorage.evalNatPoly_mono _ _ _ (fun _ => by omega)
  have hfst := flatRawWitnessBitsThresholdTrace_fst (n := n) (s := s) (m := m)
    a b dBits S
  change _ ∧ _ ∧ (flatRawWitnessBitsThresholdTrace (n := n) (s := s) (m := m)
    a b dBits S).2 ≤ _
  constructor
  · rw [hfst]
    exact hnone
  constructor
  · intro w hw
    rw [hfst] at hw
    exact hsome w hw
  · change (BinaryStorage.thresholdValueTrace n dBits).2 +
        (flatRawWitnessTrace (n := n) (s := s) (m := m) a b
          (BinaryStorage.thresholdValueTrace n dBits).1 S).2 + 1 ≤
      200 * (2 * T + 1) ^ 3 +
        Polynomial.eval (2 * T) BinaryStorage.capAwareUnivariateCost +
        30 * (T + 1) ^ 2 + 3
    rw [BinaryStorage.thresholdValueTrace_value]
    change (BinaryStorage.thresholdValueTrace n dBits).2 +
        (flatRawWitnessClampedTrace (n := n) (s := s) (m := m) a b (value dBits) S).2 + 1 ≤ _
    change (flatRawWitnessClampedTrace (n := n) (s := s) (m := m) a b (value dBits) S).2 ≤
      200 * (2 * T₀ + 1) ^ 3 +
        Polynomial.eval (2 * T₀) BinaryStorage.capAwareUnivariateCost + 2 at hcost
    omega




end FbddLow




@[expose] public section

namespace FbddLow

open FbddLow.BinaryOps



theorem flatRawWitnessUnarySparseBitsTrace_fst {n s m : ℕ}
    (left right dBits sparseCells : List Bool) :
    (flatRawWitnessUnarySparseBitsTrace (n := n) (s := s) (m := m)
      left right dBits sparseCells).1 =
    (flatRawWitnessBitsThresholdTrace (n := n) (s := s) (m := m)
      left right dBits sparseCells.length).1 := by
  simp [flatRawWitnessUnarySparseBitsTrace, BinaryStorage.unaryLengthTrace_value]

/-- Minimum-witness correctness and a polynomial explicit trace bound in the
actual flat graph, binary-threshold, and unary-sparsity input lengths. This
still does not claim a verified simulation by a standard bit machine. -/
theorem flat_sparse_witness_unary_sparse_bits_trace {n s m : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (dBits sparseCells : List Bool)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) (value dBits)).card ≤
      sparseCells.length) :
    let a := flattenDagBits (encodeDagBits E)
    let b := flattenDagBits (encodeDagBits F)
    let T := a.length + b.length + dBits.length + sparseCells.length
    ((flatRawWitnessUnarySparseBitsTrace (n := n) (s := s) (m := m)
      a b dBits sparseCells).1 = some none ↔
      ∀ x : SparseBDD.X n, weight x ≤ value dBits →
        SparseBDD.eval E.toDag x = SparseBDD.eval F.toDag x) ∧
    (∀ w, (flatRawWitnessUnarySparseBitsTrace (n := n) (s := s) (m := m)
      a b dBits sparseCells).1 = some (some w) →
      ∃ x : SparseBDD.X n, w = List.ofFn x ∧
        SparseBDD.eval E.toDag x ≠ SparseBDD.eval F.toDag x ∧
        weight x ≤ value dBits ∧
        ∀ y : SparseBDD.X n,
          SparseBDD.eval E.toDag y ≠ SparseBDD.eval F.toDag y →
            weight x ≤ weight y) ∧
    (flatRawWitnessUnarySparseBitsTrace (n := n) (s := s) (m := m)
      a b dBits sparseCells).2 ≤
      200 * (2 * T + 1) ^ 3 +
        Polynomial.eval (2 * T) BinaryStorage.capAwareUnivariateCost +
        31 * (T + 1) ^ 2 + 4 := by
  dsimp only
  have h := flat_sparse_witness_bits_threshold_trace (S := sparseCells.length)
    E F dBits hcard
  dsimp only at h
  rcases h with ⟨hnone, hsome, hcost⟩
  let a := flattenDagBits (encodeDagBits E)
  let b := flattenDagBits (encodeDagBits F)
  let T := a.length + b.length + dBits.length + sparseCells.length
  have hf := flatRawWitnessUnarySparseBitsTrace_fst (n := n) (s := s) (m := m)
    a b dBits sparseCells
  have hc := BinaryStorage.unaryLengthTrace_cost_le sparseCells
  have hs : (sparseCells.length + 1) ^ 2 ≤ (T + 1) ^ 2 :=
    Nat.pow_le_pow_left (by dsimp [T]; omega) 2
  change _ ∧ _ ∧ (flatRawWitnessUnarySparseBitsTrace (n := n) (s := s) (m := m)
    a b dBits sparseCells).2 ≤ _
  constructor
  · rw [hf]
    exact hnone
  constructor
  · intro w hw
    rw [hf] at hw
    exact hsome w hw
  · change (BinaryStorage.unaryLengthTrace sparseCells).2 +
        (flatRawWitnessBitsThresholdTrace (n := n) (s := s) (m := m)
          a b dBits (BinaryStorage.unaryLengthTrace sparseCells).1).2 + 1 ≤
      200 * (2 * T + 1) ^ 3 +
        Polynomial.eval (2 * T) BinaryStorage.capAwareUnivariateCost +
        31 * (T + 1) ^ 2 + 4
    rw [BinaryStorage.unaryLengthTrace_value]
    have hcost' : (flatRawWitnessBitsThresholdTrace (n := n) (s := s) (m := m)
        a b dBits sparseCells.length).2 ≤
      200 * (2 * T + 1) ^ 3 +
        Polynomial.eval (2 * T) BinaryStorage.capAwareUnivariateCost +
        30 * (T + 1) ^ 2 + 3 := by
      simpa [a, b, T, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hcost
    omega

/-- Well-formed input encodings always produce a search result, rather than a
decoder failure. -/
theorem flatRawWitnessUnarySparseBitsTrace_valid_result {n s m : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (dBits sparseCells : List Bool) :
    ∃ result, (flatRawWitnessUnarySparseBitsTrace (n := n) (s := s) (m := m)
      (flattenDagBits (encodeDagBits E)) (flattenDagBits (encodeDagBits F))
      dBits sparseCells).1 = some result := by
  rw [flatRawWitnessUnarySparseBitsTrace_fst, flatRawWitnessBitsThresholdTrace_fst]
  change ∃ result, (flatRawWitnessTrace
    (flattenDagBits (encodeDagBits E)) (flattenDagBits (encodeDagBits F))
    (min (value dBits) n) sparseCells.length).1 = some result
  exact ⟨_, flatRawWitnessTrace_encode_result E F⟩

/-- Under the sparse-support promise, a bounded disagreement exists exactly
when the algorithm returns a witness. -/
theorem flat_sparse_witness_unary_sparse_bits_complete {n s m : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (dBits sparseCells : List Bool)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) (value dBits)).card ≤
      sparseCells.length) :
    (∃ w, (flatRawWitnessUnarySparseBitsTrace (n := n) (s := s) (m := m)
      (flattenDagBits (encodeDagBits E)) (flattenDagBits (encodeDagBits F))
      dBits sparseCells).1 = some (some w)) ↔
    ∃ x : SparseBDD.X n, weight x ≤ value dBits ∧
      SparseBDD.eval E.toDag x ≠ SparseBDD.eval F.toDag x := by
  have h := flat_sparse_witness_unary_sparse_bits_trace E F dBits sparseCells hcard
  dsimp only at h
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨x, _, hdiff, hweight, _⟩ := h.2.1 w hw
    exact ⟨x, hweight, hdiff⟩
  · rintro ⟨x, hweight, hdiff⟩
    obtain ⟨r, hr⟩ := flatRawWitnessUnarySparseBitsTrace_valid_result E F dBits sparseCells
    cases r with
    | none => exact False.elim (hdiff (h.1.mp hr x hweight))
    | some w => exact ⟨w, hr⟩









end FbddLow




@[expose] public section

open FbddLow

open FbddLow.BinaryOps











/-- Complete witness search and its bound in the stated explicit trace model.
No standard-machine running-time claim is made. -/
theorem solution {n s m : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (dBits sparseCells : List Bool)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) (value dBits)).card ≤
      sparseCells.length) :
    let a := flattenDagBits (encodeDagBits E)
    let b := flattenDagBits (encodeDagBits F)
    let T := a.length + b.length + dBits.length + sparseCells.length
    (∃ result, (flatRawWitnessUnarySparseBitsTrace (n := n) (s := s) (m := m)
      a b dBits sparseCells).1 = some result) ∧
    ((flatRawWitnessUnarySparseBitsTrace (n := n) (s := s) (m := m)
      a b dBits sparseCells).1 = some none ↔
      ∀ x : SparseBDD.X n, weight x ≤ value dBits →
        SparseBDD.eval E.toDag x = SparseBDD.eval F.toDag x) ∧
    ((∃ w, (flatRawWitnessUnarySparseBitsTrace (n := n) (s := s) (m := m)
      a b dBits sparseCells).1 = some (some w)) ↔
      ∃ x : SparseBDD.X n, weight x ≤ value dBits ∧
        SparseBDD.eval E.toDag x ≠ SparseBDD.eval F.toDag x) ∧
    (∀ w, (flatRawWitnessUnarySparseBitsTrace (n := n) (s := s) (m := m)
      a b dBits sparseCells).1 = some (some w) →
      ∃ x : SparseBDD.X n, w = List.ofFn x ∧
        SparseBDD.eval E.toDag x ≠ SparseBDD.eval F.toDag x ∧
        weight x ≤ value dBits ∧
        ∀ y : SparseBDD.X n,
          SparseBDD.eval E.toDag y ≠ SparseBDD.eval F.toDag y →
            weight x ≤ weight y) ∧
    (flatRawWitnessUnarySparseBitsTrace (n := n) (s := s) (m := m)
      a b dBits sparseCells).2 ≤
      200 * (2 * T + 1) ^ 3 +
        Polynomial.eval (2 * T) BinaryStorage.capAwareUnivariateCost +
        31 * (T + 1) ^ 2 + 4 := by
  have h := flat_sparse_witness_unary_sparse_bits_trace E F dBits sparseCells hcard
  dsimp only at h ⊢
  exact ⟨flatRawWitnessUnarySparseBitsTrace_valid_result E F dBits sparseCells,
    h.1, flat_sparse_witness_unary_sparse_bits_complete E F dBits sparseCells hcard,
    h.2.1, h.2.2⟩








