-- Prove2me | solution 1 for GL2QFT.Circuits.stage_Mbr_uniform
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T02:13:46.616769+00:00
-- url     : https://prove2.me/submissions/c2c615c9-4174-4ece-bc05-e67abfeaee71
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_e8.hex_7b.Def_GL2QFT_Circuits_BranchFourierCoordinates
import Theorems.hex_e0.hex_72.Thm_GL2QFT_Circuits_canonMbr_Rfix_valid
import Theorems.hex_ef.hex_37.Thm_GL2QFT_Circuits_qftModN_uniform
import Theorems.hex_05.hex_4a.Thm_GL2QFT_Circuits_fieldWidths_poly
import Theorems.hex_2c.hex_fa.Thm_GL2QFT_Circuits_qMinusOne_encBin_poly
import Theorems.hex_0b.hex_5c.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame
import Theorems.hex_bb.hex_31.Thm_GL2QFT_Circuits_uniformlyImplementsOn_sum
import Theorems.hex_40.hex_42.Thm_GL2QFT_Circuits_uniformlyImplementsOn_restrict
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
import Theorems.hex_af.hex_20.Thm_GL2QFT_Circuits_branchSourceExponent_uniform
import Theorems.hex_66.hex_c2.Thm_GL2QFT_Circuits_branchFrequencyRead_uniform

open Classical
open GL2QFT GL2QFT.Supplement GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

-- Adapted from Mr Robbins’s Apache-2.0 Prove2Me construction of the binary field order,
-- submission 29213946-fc3e-40ca-a3ca-2eb9ce097e79.
namespace BranchPlusOrder

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

inductive ParseState
  | pStart | pBit | pEnd | rStart | rBit | done
  deriving DecidableEq

instance : Fintype ParseState :=
  ⟨{.pStart, .pBit, .pEnd, .rStart, .rBit, .done}, by intro s; cases s <;> simp⟩

def parsePR : Transducer where
  Q := ParseState
  initial := .pStart
  next q b := match q with
    | .pStart => if b then (.pBit, []) else (.pEnd, [false])
    | .pBit => (.pStart, [true, b])
    | .pEnd => (.rStart, [])
    | .rStart => if b then (.rBit, []) else (.done, [])
    | .rBit => (.rStart, [b])
    | .done => (.done, [])
  finish q := match q with
    | .pStart => [false]
    | .pBit => [false]
    | _ => []

def parseP : List Bool → List Bool × List Bool
  | true :: b :: xs => let res := parseP xs; (b :: res.1, res.2)
  | false :: _ :: xs => ([], xs)
  | _ => ([], [])

def parseR : List Bool → List Bool
  | true :: b :: xs => b :: parseR xs
  | _ => []

lemma parsePR_done (xs : List Bool) : parsePR.run .done xs = [] := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      change (parsePR.next .done b).2 ++ parsePR.run (parsePR.next .done b).1 xs = []
      simpa [parsePR] using ih

lemma parsePR_rStart (xs : List Bool) : parsePR.run .rStart xs = parseR xs := by
  match xs with
  | [] => rfl
  | [false] =>
      change [] ++ parsePR.run .done [] = []
      rw [parsePR_done]
      rfl
  | [true] => rfl
  | false :: b :: xs' =>
      change [] ++ parsePR.run .done (b :: xs') = []
      rw [parsePR_done]
      rfl
  | true :: b :: xs' =>
      change [] ++ ([b] ++ parsePR.run .rStart xs') = b :: parseR xs'
      rw [parsePR_rStart xs']
      rfl
termination_by xs.length

lemma parsePR_pStart (xs : List Bool) :
    parsePR.run .pStart xs = encodePair id id ((parseP xs).1, parseR (parseP xs).2) := by
  match xs with
  | [] => rfl
  | [false] => rfl
  | [true] => rfl
  | false :: b :: xs' =>
      change [false] ++ ([] ++ parsePR.run .rStart xs') = quote [] ++ parseR xs'
      rw [parsePR_rStart xs']
      rfl
  | true :: b :: xs' =>
      change [] ++ ([true, b] ++ parsePR.run .pStart xs') =
        quote (b :: (parseP xs').1) ++ parseR (parseP xs').2
      rw [parsePR_pStart xs']
      rfl
termination_by xs.length

lemma parseP_encBin_bits (bs tail : List Bool) :
    parseP ((bs.flatMap (fun β => [true, β]) ++ [false, false]) ++ tail) = (bs, tail) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simpa [List.flatMap_cons, List.append_assoc, parseP] using
        congrArg (fun p => (b :: p.1, p.2)) ih

lemma parseR_encBin_bits (bs tail : List Bool) :
    parseR ((bs.flatMap (fun β => [true, β]) ++ [false, false]) ++ tail) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simpa [List.flatMap_cons, List.append_assoc, parseR] using congrArg (List.cons b) ih

lemma parseP_encBin (m : ℕ) (tail : List Bool) :
    parseP (LocalHamiltonian.encBin m ++ tail) = (m.bits, tail) :=
  parseP_encBin_bits m.bits tail

lemma parseR_encBin (m : ℕ) (tail : List Bool) :
    parseR (LocalHamiltonian.encBin m ++ tail) = m.bits :=
  parseR_encBin_bits m.bits tail

def pVal (xs : List Bool) : ℕ := Word.value (parseP xs).1
def rVal (xs : List Bool) : ℕ := Word.value (parseR (parseP xs).2)

lemma pVal_encData (D : FieldData) : pVal D.encData = D.p := by
  unfold pVal FieldData.encData
  simp only [List.append_assoc]
  rw [parseP_encBin, Word.value_bits]

lemma rVal_encData (D : FieldData) : rVal D.encData = D.r := by
  unfold rVal FieldData.encData
  simp only [List.append_assoc]
  rw [parseP_encBin, parseR_encBin, Word.value_bits]

lemma flatMap_encBin_length (ls : List ℕ) (g : ℕ → ℕ) :
    ls.length ≤ (ls.flatMap fun j => LocalHamiltonian.encBin (g j)).length := by
  induction ls with
  | nil => simp
  | cons x ls ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        LocalHamiltonian.encBin] at ih ⊢
      omega

lemma r_le_encData_length (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h := flatMap_encBin_length (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  rw [List.length_range] at h
  simp only [List.length_append]
  omega

noncomputable def parseNatPairProg :
    PolyProgram id (encodePair Nat.bits Nat.bits) (fun xs => (pVal xs, rVal xs)) :=
  (parsePR.program.recode id (fun _ => rfl) parsePR_pStart).comp
    (PolyProgram.product PolyProgram.toBits PolyProgram.toBits)

@[fun_prop] theorem parseNatPair_poly : Automatic.Poly (fun xs : List Bool => (pVal xs, rVal xs)) :=
  ⟨(BooleanLists.unpackProgram.comp parseNatPairProg).congr _ (fun _ => rfl)⟩

@[fun_prop] theorem pVal_poly : Automatic.Poly pVal :=
  Automatic.Poly.comp (f := Prod.fst) Automatic.Poly.fst parseNatPair_poly

@[fun_prop] theorem rVal_poly : Automatic.Poly rVal :=
  Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd parseNatPair_poly

def powStep (st : ℕ × (ℕ × ℕ)) (_ : Bool) : ℕ × (ℕ × ℕ) :=
  if st.2.1 = 0 then st else (st.1, (st.2.1 - 1, st.2.2 * st.1))

@[fun_prop] theorem powStep_poly :
    Automatic.Poly (fun x : (ℕ × (ℕ × ℕ)) × Bool => powStep x.1 x.2) := by
  unfold powStep
  exact Automatic.Poly.ite_prop
    (Automatic.Poly.nat_eq_comp
      (Automatic.Poly.comp (f := Prod.fst) Automatic.Poly.fst
        (Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd Automatic.Poly.fst))
      (Automatic.Poly.const 0))
    (by fun_prop) (by fun_prop)

lemma powStep_fold_eq (ls : List Bool) (p r acc : ℕ) :
    ls.foldl (fun st a => powStep st a) (p, r, acc) =
      (p, r - ls.length, acc * p ^ min r ls.length) := by
  induction ls generalizing r acc with
  | nil => simp
  | cons a ls ih =>
      simp only [List.foldl_cons, List.length_cons]
      cases r with
      | zero =>
          have h0 : powStep (p, 0, acc) a = (p, 0, acc) := rfl
          rw [h0]
          simpa using ih 0 acc
      | succ r' =>
          have h1 : powStep (p, r' + 1, acc) a = (p, r', acc * p) := by simp [powStep]
          rw [h1, ih r' (acc * p)]
          have hmin : min (r' + 1) (ls.length + 1) = min r' ls.length + 1 := by omega
          rw [hmin, pow_succ']
          simp [mul_assoc]

lemma powStep_fold_bound (pre : List Bool) (st : ℕ × (ℕ × ℕ)) :
    let res := pre.foldl (fun s a => powStep s a) st
    res.1 = st.1 ∧ res.2.1 ≤ st.2.1 ∧
      res.2.2.bits.length ≤ st.2.2.bits.length + pre.length * st.1.bits.length := by
  induction pre generalizing st with
  | nil => simp
  | cons a pre ih =>
      simp only [List.foldl_cons, List.length_cons]
      by_cases hz : st.2.1 = 0
      · have h0 : powStep st a = st := by simp [powStep, hz]
        rw [h0]
        have h := ih st
        exact ⟨h.1, h.2.1, h.2.2.trans (by nlinarith)⟩
      · have h1 : powStep st a = (st.1, (st.2.1 - 1, st.2.2 * st.1)) := by simp [powStep, hz]
        rw [h1]
        have h := ih (st.1, (st.2.1 - 1, st.2.2 * st.1))
        have hm := NatBinary.mul_length st.2.2 st.1
        refine ⟨h.1, h.2.1.trans (Nat.sub_le _ _), ?_⟩
        calc
          (pre.foldl (fun s a => powStep s a) (st.1, st.2.1 - 1, st.2.2 * st.1)).2.2.bits.length
              ≤ (st.2.2 * st.1).bits.length + pre.length * st.1.bits.length := h.2.2
          _ ≤ (st.2.2.bits.length + st.1.bits.length) + pre.length * st.1.bits.length :=
              Nat.add_le_add_right hm _
          _ = st.2.2.bits.length + (pre.length + 1) * st.1.bits.length := by
              rw [Nat.add_mul, one_mul]; omega

noncomputable def powFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (encodePair Nat.bits (encodePair Nat.bits Nat.bits)))
      (encodePair Nat.bits (encodePair Nat.bits Nat.bits))
      (fun x : List Bool × (ℕ × (ℕ × ℕ)) => x.1.foldl (fun s a => powStep s a) x.2) := by
  refine PolyProgram.listFold powStep_poly.program false (X + X ^ 2) (fun as st pre suf he => ?_)
  have hb := powStep_fold_bound pre st
  have hlen := NatBinary.length_mono hb.2.1
  have hpre : pre.length ≤ (encodeList encodeBool as).length := by
    have h1 : pre.length ≤ as.length := by rw [he, List.length_append]; omega
    exact h1.trans (EncodedList.length_le encodeBool as)
  let N := (encodePair (encodeList encodeBool) (encodePair Nat.bits (encodePair Nat.bits Nat.bits)) (as, st)).length
  have hN_list : (encodeList encodeBool as).length ≤ N := by
    simp only [N, encodePair_length]; omega
  have hN_st : (encodePair Nat.bits (encodePair Nat.bits Nat.bits) st).length ≤ N := by
    simp only [N, encodePair_length]; omega
  have hst1 : st.1.bits.length ≤ N := by
    have h0 : st.1.bits.length ≤ (encodePair Nat.bits (encodePair Nat.bits Nat.bits) st).length := by
      simp only [encodePair_length]; omega
    exact h0.trans hN_st
  have hmul : pre.length * st.1.bits.length ≤ N ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (hpre.trans hN_list) hst1
  change (encodePair Nat.bits (encodePair Nat.bits Nat.bits) (pre.foldl (fun s a => powStep s a) st)).length ≤
    (X + X ^ 2).eval N
  simp only [eval_add, eval_X, eval_pow]
  simp only [encodePair_length, hb.1]
  have h_res22 := hb.2.2
  simp only [encodePair_length] at hN_st
  omega

@[fun_prop] theorem powFold_poly :
    Automatic.Poly (fun x : List Bool × (ℕ × (ℕ × ℕ)) => x.1.foldl (fun s a => powStep s a) x.2) :=
  ⟨powFoldProg⟩

def qRaw (xs : List Bool) : ℕ :=
  (xs.foldl (fun s a => powStep s a) (pVal xs, rVal xs, 1)).2.2

@[fun_prop] theorem qRaw_poly : Automatic.Poly qRaw := by
  unfold qRaw
  exact Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd
    (Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd
      (Automatic.Poly.comp powFold_poly
        (Automatic.Poly.pair Automatic.Poly.identity
          (Automatic.Poly.pair pVal_poly
            (Automatic.Poly.pair rVal_poly (Automatic.Poly.const 1))))))

lemma qRaw_eq (xs : List Bool) : qRaw xs = (pVal xs) ^ min (rVal xs) xs.length := by
  unfold qRaw
  rw [powStep_fold_eq, one_mul]

lemma qRaw_encData (D : FieldData) : qRaw D.encData = D.q := by
  rw [qRaw_eq, pVal_encData, rVal_encData, min_eq_left (r_le_encData_length D)]
  rfl

def qPlusOneRaw (xs : List Bool) : ℕ := qRaw xs + 1

@[fun_prop] theorem qPlusOneRaw_poly : Automatic.Poly qPlusOneRaw := by
  unfold qPlusOneRaw
  have h : Automatic.Poly (fun xs : List Bool => (qRaw xs, (1 : ℕ))) :=
    Automatic.Poly.pair qRaw_poly (Automatic.Poly.const 1)
  exact Automatic.Poly.nat_add.comp h

lemma qPlusOneRaw_encData (D : FieldData) : qPlusOneRaw D.encData = D.q + 1 := by
  unfold qPlusOneRaw
  rw [qRaw_encData]

noncomputable def qPlusOneBitsProg : PolyProgram id Nat.bits qPlusOneRaw :=
  (BooleanLists.packProgram.comp qPlusOneRaw_poly.program).recode id (fun _ => rfl) (fun _ => rfl)

def encBinTransducer : Transducer where
  Q := Unit
  initial := ()
  next _ b := ((), [true, b])
  finish _ := [false, false]

lemma encBinTransducer_run (bs : List Bool) :
    encBinTransducer.run () bs = bs.flatMap (fun β => [true, β]) ++ [false, false] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      change [true, b] ++ encBinTransducer.run () bs = _
      rw [ih]
      rfl

noncomputable def encBinFromBitsProg : PolyProgram Nat.bits id (fun n => LocalHamiltonian.encBin n) :=
  encBinTransducer.program.recode Nat.bits (fun _ => rfl) (fun n => by
    change encBinTransducer.run () n.bits = LocalHamiltonian.encBin n
    rw [encBinTransducer_run]
    rfl)

end BranchPlusOrder

open OAI.MetricKMedian.Binary

theorem branchPlusOrderPoly : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D : FieldData, f D.encData = LocalHamiltonian.encBin (D.q + 1) := by
  let P : PolyProgram id id (fun xs => LocalHamiltonian.encBin (BranchPlusOrder.qPlusOneRaw xs)) :=
    (BranchPlusOrder.qPlusOneBitsProg.comp BranchPlusOrder.encBinFromBitsProg).congr _
      (fun _ => rfl)
  refine ⟨fun xs => LocalHamiltonian.encBin (BranchPlusOrder.qPlusOneRaw xs), ⟨P.stock⟩, ?_⟩
  intro D
  change LocalHamiltonian.encBin (BranchPlusOrder.qPlusOneRaw D.encData) = _
  rw [BranchPlusOrder.qPlusOneRaw_encData]

noncomputable section
open Classical GL2QFT GL2QFT.FieldData GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity
open scoped Matrix ComplexConjugate
namespace BranchFourier
-- Basic finite-field and character lemmas adapted from dmitry’s Apache-2.0 proof of canonMbr_Rfix_valid.
private lemma q_pos (D : FieldData) : 0 < D.q := by
  have := D.one_lt_q
  omega

private lemma q_sq_sub_one_ne_zero (D : FieldData) : D.q ^ 2 - 1 ≠ 0 := by
  have hq : 1 < D.q := D.one_lt_q
  have hq2 : 4 ≤ D.q ^ 2 := by nlinarith
  omega

private lemma q_sq_sub_one_eq_mul (D : FieldData) :
    D.q ^ 2 - 1 = (D.q + 1) * (D.q - 1) := by
  have hq := D.one_lt_q
  zify [hq.le, show 1 ≤ D.q ^ 2 by nlinarith]
  ring

private lemma finrank_fq (D : FieldData) : Module.finrank (ZMod D.p) D.Fq = D.r := by
  have h := (AdjoinRoot.powerBasis' D.f_monic).finrank
  rwa [AdjoinRoot.powerBasis'_dim, D.f_deg] at h

private lemma finrank_fq2 (D : FieldData) : Module.finrank D.Fq D.Fq2 = 2 := by
  have h := (AdjoinRoot.powerBasis' D.F_monic).finrank
  rwa [AdjoinRoot.powerBasis'_dim, D.F_deg] at h

private lemma card_fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := ZMod D.p) (V := D.Fq),
    Nat.card_zmod, finrank_fq, FieldData.q]

private lemma natCard_fq (D : FieldData) : Nat.card D.Fq = D.q := by
  rw [← Fintype.card_eq_nat_card, card_fq]

private lemma card_fq2 (D : FieldData) : Fintype.card D.Fq2 = D.q ^ 2 := by
  rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := D.Fq) (V := D.Fq2),
    natCard_fq, finrank_fq2]

private lemma natCard_fq2 (D : FieldData) : Nat.card D.Fq2 = D.q ^ 2 := by
  rw [← Fintype.card_eq_nat_card, card_fq2]

private lemma charP_fq (D : FieldData) : CharP D.Fq D.p := by
  have : Fact D.p.Prime := ⟨D.hp⟩
  exact (Algebra.charP_iff (ZMod D.p) D.Fq D.p).mp (ZMod.charP D.p)

private lemma charP_fq2 (D : FieldData) : CharP D.Fq2 D.p := by
  have : CharP D.Fq D.p := charP_fq D
  exact (Algebra.charP_iff D.Fq D.Fq2 D.p).mp this

private lemma fq_isDomain (D : FieldData) : IsDomain D.Fq :=
  AdjoinRoot.isDomain_of_prime D.f_irr.prime

private lemma fq2_isDomain (D : FieldData) : IsDomain D.Fq2 :=
  have := fq_isDomain D
  AdjoinRoot.isDomain_of_prime D.F_irr.prime

private lemma fq2_pow_ne_zero (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) (n : ℕ) : z ^ n ≠ 0 := by
  have := fq2_isDomain D
  exact pow_ne_zero n hz

private lemma fq_pow_q (D : FieldData) (x : D.Fq) : x ^ D.q = x := by
  simpa [card_fq D] using FiniteField.pow_card x

private def fq2Frob (D : FieldData) : D.Fq2 →+* D.Fq2 :=
  letI : CharP D.Fq2 D.p := charP_fq2 D
  (frobenius D.Fq2 D.p) ^ D.r

private lemma fq2Frob_apply (D : FieldData) (z : D.Fq2) : fq2Frob D z = z ^ D.q := by
  have : CharP D.Fq2 D.p := charP_fq2 D
  simp [fq2Frob, iterate_frobenius, FieldData.q]

private lemma field_div_zero {K : Type*} [Field K] (a : K) : a / 0 = 0 := div_zero a

private lemma field_zero_pow {K : Type*} [Field K] {n : ℕ} (hn : n ≠ 0) : (0 : K) ^ n = 0 := zero_pow hn

private lemma field_div_eq_div_iff {K : Type*} [Field K] {a b c d : K}
    (hb : b ≠ 0) (hd : d ≠ 0) : a / b = c / d ↔ a * d = c * b := div_eq_div_iff hb hd

private lemma fq2_div_pow_q (D : FieldData) (z w : D.Fq2) :
    (z / w) ^ D.q = z ^ D.q / w ^ D.q := by
  by_cases hw : w = 0
  · subst hw; rw [field_div_zero, field_zero_pow (q_pos D).ne', field_div_zero]
  · have hwq : w ^ D.q ≠ 0 := fq2_pow_ne_zero D hw D.q
    apply mul_right_cancel₀ hwq
    rw [div_mul_cancel₀ _ hwq, ← fq2Frob_apply, ← fq2Frob_apply, ← fq2Frob_apply,
      ← (fq2Frob D).map_mul, div_mul_cancel₀ _ hw]

private lemma algebraMap_nrm (D : FieldData) (z : D.Fq2) :
    algebraMap D.Fq D.Fq2 (D.nrm z) = z ^ (D.q + 1) := by
  have h := FiniteField.algebraMap_norm_eq_pow_sum D.Fq D.Fq2 z
  rw [finrank_fq2, natCard_fq, Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [FieldData.nrm, add_comm] using h

private lemma algebraMap_gen (D : FieldData) :
    algebraMap D.Fq D.Fq2 D.gen = D.h ^ (D.q + 1) := by
  simpa [FieldData.gen, FieldData.nrm] using algebraMap_nrm D D.h

private lemma fq2_pow_q_eq_self_iff (D : FieldData) (z : D.Fq2) :
    z ^ D.q = z ↔ z ∈ Set.range (algebraMap D.Fq D.Fq2) := by
  have := fq2_isDomain D
  constructor
  · intro hz
    let P : Polynomial D.Fq2 := Polynomial.X ^ D.q - Polynomial.X
    have hq : 1 < D.q := D.one_lt_q
    have hP_deg : P.natDegree = D.q := by
      have hlt : (Polynomial.X : Polynomial D.Fq2).natDegree <
          (Polynomial.X ^ D.q : Polynomial D.Fq2).natDegree := by simpa using hq
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hP_ne : P ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
    let S : Finset D.Fq2 := Finset.univ.image (algebraMap D.Fq D.Fq2)
    have hS_sub : S ⊆ P.roots.toFinset := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨x, _, rfl⟩ := hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_X,
        ← map_pow, fq_pow_q, sub_self]
    have hS_card : S.card = D.q := by
      rw [Finset.card_image_of_injective _ (FaithfulSMul.algebraMap_injective D.Fq D.Fq2),
        Finset.card_univ, card_fq]
    have hroots_card : P.roots.toFinset.card ≤ D.q := by
      calc P.roots.toFinset.card
          ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = D.q := hP_deg
    have heq : P.roots.toFinset = S :=
      (Finset.eq_of_subset_of_card_le hS_sub (hroots_card.trans hS_card.symm.le)).symm
    have hz_mem : z ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_X, hz, sub_self]
    rw [heq, Finset.mem_image] at hz_mem
    obtain ⟨x, _, hx⟩ := hz_mem
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    rw [← map_pow, fq_pow_q]

private lemma h_ne_zero (D : FieldData) : D.h ≠ 0 := by
  intro hz
  have h1 : orderOf D.h = D.q ^ 2 - 1 := D.h_order
  rw [hz, orderOf_zero] at h1
  have h2 := q_sq_sub_one_ne_zero D
  change (0 : ℕ) = D.q ^ 2 - 1 at h1
  exact h2 h1.symm

private lemma orderOf_gen (D : FieldData) : orderOf D.gen = D.q - 1 := by
  have hinj : Function.Injective (algebraMap D.Fq D.Fq2) :=
    FaithfulSMul.algebraMap_injective D.Fq D.Fq2
  have h1 : orderOf D.gen = orderOf ((algebraMap D.Fq D.Fq2).toMonoidHom D.gen) :=
    (orderOf_injective (algebraMap D.Fq D.Fq2).toMonoidHom hinj D.gen).symm
  rw [h1, RingHom.toMonoidHom_eq_coe, RingHom.coe_monoidHom_mk]
  change orderOf (algebraMap D.Fq D.Fq2 D.gen) = D.q - 1
  rw [algebraMap_gen, orderOf_pow' D.h (by omega), D.h_order]
  change (D.q ^ 2 - 1) / Nat.gcd (D.q ^ 2 - 1) (D.q + 1) = D.q - 1
  rw [q_sq_sub_one_eq_mul, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by omega)]

private lemma gen_ne_zero (D : FieldData) : D.gen ≠ 0 := by
  intro hz
  have h1 := orderOf_gen D
  rw [hz, orderOf_zero] at h1
  have hq := D.one_lt_q
  omega

private lemma exists_h_pow (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) :
    ∃ n : ℕ, D.h ^ n = z := by
  let hu : D.Fq2ˣ := Units.mk0 D.h (h_ne_zero D)
  let zu : D.Fq2ˣ := Units.mk0 z hz
  have hord : orderOf hu = D.q ^ 2 - 1 := by
    rw [← orderOf_units, show (hu : D.Fq2) = D.h from rfl, D.h_order]; rfl
  have hcard : Nat.card D.Fq2ˣ = D.q ^ 2 - 1 := by
    calc Nat.card D.Fq2ˣ = Nat.card D.Fq2 - 1 := by convert Nat.card_units D.Fq2
      _ = D.q ^ 2 - 1 := by rw [natCard_fq2]
  have htop : Subgroup.zpowers hu = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])
  obtain ⟨k, hk⟩ := htop ▸ Subgroup.mem_top zu
  have hq : 1 < D.q := D.one_lt_q
  have hq2 : 4 ≤ D.q ^ 2 := by nlinarith
  have hpos : (0 : ℤ) < orderOf hu := by rw [hord]; omega
  let m : ℕ := Int.toNat (k % (orderOf hu : ℤ))
  have hm : (m : ℤ) = k % (orderOf hu : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')
  refine ⟨m, ?_⟩
  have hn : hu ^ m = zu := by
    rw [← zpow_natCast, hm]
    calc hu ^ (k % (orderOf hu : ℤ))
        = hu ^ (k % (orderOf hu : ℤ)) * (hu ^ (orderOf hu : ℤ)) ^ (k / (orderOf hu : ℤ)) := by
            rw [zpow_natCast, pow_orderOf_eq_one hu, one_zpow, mul_one]
      _ = hu ^ (k % (orderOf hu : ℤ) + (orderOf hu : ℤ) * (k / (orderOf hu : ℤ))) := by
            rw [← zpow_mul, ← zpow_add]
      _ = hu ^ k := by rw [Int.emod_add_mul_ediv]
      _ = zu := hk
  exact congrArg Units.val hn

private lemma exists_gen_pow (D : FieldData) {x : D.Fq} (hx : x ≠ 0) :
    ∃ n : ℕ, D.gen ^ n = x := by
  let gu : D.Fqˣ := Units.mk0 D.gen (gen_ne_zero D)
  let xu : D.Fqˣ := Units.mk0 x hx
  have hord : orderOf gu = D.q - 1 := by
    rw [← orderOf_units, show (gu : D.Fq) = D.gen from rfl, orderOf_gen]
  have hcard : Nat.card D.Fqˣ = D.q - 1 := by rw [Nat.card_units, natCard_fq]
  have htop : Subgroup.zpowers gu = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])
  obtain ⟨k, hk⟩ := htop ▸ Subgroup.mem_top xu
  have hq : 1 < D.q := D.one_lt_q
  have hpos : (0 : ℤ) < orderOf gu := by rw [hord]; omega
  let m : ℕ := Int.toNat (k % (orderOf gu : ℤ))
  have hm : (m : ℤ) = k % (orderOf gu : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')
  refine ⟨m, ?_⟩
  have hn : gu ^ m = xu := by
    rw [← zpow_natCast, hm]
    calc gu ^ (k % (orderOf gu : ℤ))
        = gu ^ (k % (orderOf gu : ℤ)) * (gu ^ (orderOf gu : ℤ)) ^ (k / (orderOf gu : ℤ)) := by
            rw [zpow_natCast, pow_orderOf_eq_one gu, one_zpow, mul_one]
      _ = gu ^ (k % (orderOf gu : ℤ) + (orderOf gu : ℤ) * (k / (orderOf gu : ℤ))) := by
            rw [← zpow_mul, ← zpow_add]
      _ = gu ^ k := by rw [Int.emod_add_mul_ediv]
      _ = xu := hk
  exact congrArg Units.val hn

private lemma gen_pow_dlog (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.gen ^ D.dlog x = x := by
  have h := exists_gen_pow D hx
  simpa [FieldData.dlog, dif_pos h] using Nat.find_spec h

private lemma h_pow_dlog2 (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) : D.h ^ D.dlog2 z = z := by
  have h := exists_h_pow D hz
  simpa [FieldData.dlog2, dif_pos h] using Nat.find_spec h

private lemma dlog2_modEq_of_pow (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) {n : ℕ}
    (hn : D.h ^ n = z) : D.dlog2 z ≡ n [MOD (D.q ^ 2 - 1)] := by
  let hu : D.Fq2ˣ := Units.mk0 D.h (h_ne_zero D)
  have hpow : hu ^ D.dlog2 z = hu ^ n := by ext; simp [hu, h_pow_dlog2 D hz, hn]
  have hord : orderOf hu = D.q ^ 2 - 1 := by
    rw [← orderOf_units, show (hu : D.Fq2) = D.h from rfl, D.h_order]; rfl
  rwa [pow_eq_pow_iff_modEq, hord] at hpow

private lemma dlog_lt (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.dlog x < D.q - 1 := by
  have hq : 1 < D.q := D.one_lt_q
  have h := exists_gen_pow D hx
  by_contra hge
  push Not at hge
  have hlt : D.dlog x % (D.q - 1) < D.q - 1 := Nat.mod_lt _ (by omega)
  have hpow : D.gen ^ (D.dlog x % (D.q - 1)) = x := by
    have hmod := Nat.div_add_mod (D.dlog x) (D.q - 1)
    have hgen : D.gen ^ (D.q - 1) = 1 := by
      rw [← orderOf_gen D]; exact pow_orderOf_eq_one D.gen
    calc D.gen ^ (D.dlog x % (D.q - 1))
        = (D.gen ^ (D.q - 1)) ^ (D.dlog x / (D.q - 1)) * D.gen ^ (D.dlog x % (D.q - 1)) := by
            rw [hgen, one_pow, one_mul]
      _ = D.gen ^ ((D.q - 1) * (D.dlog x / (D.q - 1)) + D.dlog x % (D.q - 1)) := by
            rw [pow_add, pow_mul]
      _ = D.gen ^ D.dlog x := by rw [hmod]
      _ = x := gen_pow_dlog D hx
  have hmin : Nat.find h ≤ D.dlog x % (D.q - 1) := Nat.find_min' h hpow
  have hd : D.dlog x = Nat.find h := by simp [FieldData.dlog, dif_pos h]
  omega

private lemma dlog2_lt (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) : D.dlog2 z < D.q ^ 2 - 1 := by
  have hq : 1 < D.q := D.one_lt_q
  have hq2 : 4 ≤ D.q ^ 2 := by nlinarith
  have h := exists_h_pow D hz
  by_contra hge
  push Not at hge
  have hlt : D.dlog2 z % (D.q ^ 2 - 1) < D.q ^ 2 - 1 := Nat.mod_lt _ (by omega)
  have hpow : D.h ^ (D.dlog2 z % (D.q ^ 2 - 1)) = z := by
    have hmod := Nat.div_add_mod (D.dlog2 z) (D.q ^ 2 - 1)
    have hh : D.h ^ (D.q ^ 2 - 1) = 1 := by
      rw [show D.q ^ 2 - 1 = orderOf D.h from D.h_order.symm]; exact pow_orderOf_eq_one D.h
    calc D.h ^ (D.dlog2 z % (D.q ^ 2 - 1))
        = (D.h ^ (D.q ^ 2 - 1)) ^ (D.dlog2 z / (D.q ^ 2 - 1)) * D.h ^ (D.dlog2 z % (D.q ^ 2 - 1)) := by
            rw [hh, one_pow, one_mul]
      _ = D.h ^ ((D.q ^ 2 - 1) * (D.dlog2 z / (D.q ^ 2 - 1)) + D.dlog2 z % (D.q ^ 2 - 1)) := by
            rw [pow_add, pow_mul]
      _ = D.h ^ D.dlog2 z := by rw [hmod]
      _ = z := h_pow_dlog2 D hz
  have hmin : Nat.find h ≤ D.dlog2 z % (D.q ^ 2 - 1) := Nat.find_min' h hpow
  have hd : D.dlog2 z = Nat.find h := by simp [FieldData.dlog2, dif_pos h]
  omega

private lemma exp_two_pi_I_div_eq_of_modEq {n a b : ℕ} (hn : n ≠ 0) (h : a ≡ b [MOD n]) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (n : ℂ)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp h
  have hbc : (b : ℂ) = (a : ℂ) + (k : ℂ) * (n : ℂ) := by
    have := congrArg (fun t : ℤ => (t : ℂ)) hk
    push_cast at this
    linear_combination this
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-k, ?_⟩
  rw [hbc]
  field_simp
  push_cast
  ring

private lemma chi_zero_right (D : FieldData) (α : D.Lab) : D.chi α 0 = 0 := by simp [FieldData.chi]

private lemma chi_zero_left (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.chi 0 x = 1 := by
  simp [FieldData.chi, hx]

private lemma theta_zero_right (D : FieldData) (k : D.Lab2) : D.theta k 0 = 0 := by simp [FieldData.theta]

private lemma theta_mul (D : FieldData) (k : D.Lab2) (z w : D.Fq2) :
    D.theta k (z * w) = D.theta k z * D.theta k w := by
  by_cases hz : z = 0
  · subst hz; simp [theta_zero_right]
  by_cases hw : w = 0
  · subst hw; simp [theta_zero_right]
  have hzw : z * w ≠ 0 := mul_ne_zero hz hw
  simp only [FieldData.theta, if_neg hz, if_neg hw, if_neg hzw, ← Complex.exp_add]
  have hmod : D.dlog2 (z * w) ≡ D.dlog2 z + D.dlog2 w [MOD (D.q ^ 2 - 1)] :=
    dlog2_modEq_of_pow D hzw (by rw [pow_add, h_pow_dlog2 D hz, h_pow_dlog2 D hw])
  have hmod' : k.val * D.dlog2 (z * w) ≡ k.val * D.dlog2 z + k.val * D.dlog2 w [MOD (D.q ^ 2 - 1)] := by
    simpa [mul_add] using hmod.mul_left k.val
  rw [exp_two_pi_I_div_eq_of_modEq (q_sq_sub_one_ne_zero D) hmod']
  congr 1; push_cast; ring

private lemma theta_algebraMap (D : FieldData) (k : D.Lab2) (x : D.Fq) :
    D.theta k (algebraMap D.Fq D.Fq2 x) = D.chi (D.restrLab k) x := by
  by_cases hx : x = 0
  · subst hx; rw [map_zero, theta_zero_right, chi_zero_right]
  have hax : algebraMap D.Fq D.Fq2 x ≠ 0 := by simpa [map_eq_zero] using hx
  simp only [FieldData.theta, FieldData.chi, if_neg hax, if_neg hx]
  have hpow : D.h ^ ((D.q + 1) * D.dlog x) = algebraMap D.Fq D.Fq2 x := by
    rw [pow_mul, ← algebraMap_gen, ← map_pow, gen_pow_dlog D hx]
  have hmod1 : D.dlog2 (algebraMap D.Fq D.Fq2 x) ≡ (D.q + 1) * D.dlog x [MOD (D.q ^ 2 - 1)] :=
    dlog2_modEq_of_pow D hax hpow
  rw [exp_two_pi_I_div_eq_of_modEq (q_sq_sub_one_ne_zero D) (hmod1.mul_left k.val)]
  have hmod2 : (D.restrLab k).val ≡ k.val [MOD (D.q - 1)] := by
    simp only [FieldData.restrLab, ZMod.val_natCast]; exact Nat.mod_modEq _ _
  have hq1 : D.q - 1 ≠ 0 := by have := D.one_lt_q; omega
  rw [exp_two_pi_I_div_eq_of_modEq hq1 (hmod2.mul_right (D.dlog x))]
  congr 1
  have hfac : ((D.q ^ 2 - 1 : ℕ) : ℂ) = ((D.q + 1 : ℕ) : ℂ) * ((D.q - 1 : ℕ) : ℂ) := by
    exact_mod_cast q_sq_sub_one_eq_mul D
  have hq1' : ((D.q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq2' : ((D.q - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq1
  rw [hfac]; push_cast; field_simp

private lemma restrLab_add (D : FieldData) (k₁ k₂ : D.Lab2) :
    D.restrLab (k₁ + k₂) = D.restrLab k₁ + D.restrLab k₂ := by
  simp only [FieldData.restrLab]
  have hq : (D.q - 1) ∣ (D.q ^ 2 - 1) := ⟨D.q + 1, by rw [q_sq_sub_one_eq_mul, mul_comm]⟩
  have hmod := Nat.ModEq.of_dvd hq
    (by rw [ZMod.val_add]; exact Nat.mod_modEq _ _ : (k₁ + k₂).val ≡ k₁.val + k₂.val [MOD (D.q ^ 2 - 1)])
  rw [← ZMod.natCast_eq_natCast_iff] at hmod
  simpa [Nat.cast_add] using hmod

private lemma restrLab_neg (D : FieldData) (k : D.Lab2) : D.restrLab (-k) = -D.restrLab k := by
  apply eq_neg_of_add_eq_zero_left
  rw [← restrLab_add, neg_add_cancel]; simp [FieldData.restrLab]

private lemma restrLab_sub (D : FieldData) (k₁ k₂ : D.Lab2) :
    D.restrLab (k₁ - k₂) = D.restrLab k₁ - D.restrLab k₂ := by
  rw [sub_eq_add_neg, restrLab_add, restrLab_neg, sub_eq_add_neg]

private lemma restrLab_theta0 (D : FieldData) (γ : D.Lab) : D.restrLab (theta0Lab D γ) = γ := by
  simp only [FieldData.restrLab, theta0Lab]
  have hq : D.q - 1 < D.q ^ 2 - 1 := by
    have hq1 := D.one_lt_q
    have hq2 : D.q < D.q ^ 2 := by nlinarith
    omega
  have hlt : γ.val < D.q ^ 2 - 1 := (ZMod.val_lt γ).trans hq
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]

private lemma kerChar_eq_theta (D : FieldData) {m : D.Lab2} (hm : D.restrLab m = 0)
    {w : D.Fq2} (hw : w ≠ 0) :
    kerChar D m (w / w ^ D.q) = D.theta m w := by
  have hex : ∃ w' : D.Fq2, w' ≠ 0 ∧ w' / w' ^ D.q = w / w ^ D.q := ⟨w, hw, rfl⟩
  simp only [kerChar, dif_pos hex]
  set w' := Classical.choose hex
  have hw' : w' ≠ 0 := (Classical.choose_spec hex).1
  have heq : w' / w' ^ D.q = w / w ^ D.q := (Classical.choose_spec hex).2
  have hpow : (w' / w) ^ D.q = w' / w := by
    rw [fq2_div_pow_q]
    have h2 : w' ^ D.q ≠ 0 := fq2_pow_ne_zero D hw' D.q
    have h3 : w ^ D.q ≠ 0 := fq2_pow_ne_zero D hw D.q
    rw [field_div_eq_div_iff h2 h3] at heq
    rw [field_div_eq_div_iff h3 hw]
    linear_combination -heq
  obtain ⟨x, hx⟩ := (fq2_pow_q_eq_self_iff D (w' / w)).mp hpow
  have hw'_eq : w' = algebraMap D.Fq D.Fq2 x * w := by rw [hx, div_mul_cancel₀ _ hw]
  have hx0 : x ≠ 0 := by
    intro hx0; rw [hx0, map_zero, zero_mul] at hw'_eq; exact hw' hw'_eq
  rw [hw'_eq, theta_mul, theta_algebraMap, hm, chi_zero_left D hx0, one_mul]

private abbrev KIndex (D : FieldData) := ZMod (D.q + 1)
private abbrev Fiber (D : FieldData) (γ : D.Lab) := {θ : D.Lab2 // D.restrLab θ = γ}
private def nsIdx (D : FieldData) (r : D.Fq2) : KIndex D :=
  ((D.dlog2 r⁻¹ / (D.q-1) : ℕ) : KIndex D)
private def charIdx (D : FieldData) (γ : D.Lab) (θ : Fiber D γ) : KIndex D :=
  (((θ.1 - theta0Lab D γ).val / (D.q-1) : ℕ) : KIndex D)

private theorem split_coeff (D : FieldData) (a : D.Fq) :
    ((AdjoinRoot.modByMonicHom D.F_monic) (algebraMap D.Fq D.Fq2 a)).coeff 0 = a := by
  change ((AdjoinRoot.modByMonicHom D.F_monic) (AdjoinRoot.mk D.F (Polynomial.C a))).coeff 0 = a
  rw [AdjoinRoot.modByMonicHom_mk, (Polynomial.modByMonic_eq_self_iff D.F_monic).mpr]
  · simp
  · apply Polynomial.degree_lt_degree
    simp [D.F_deg]

private theorem divide_exponent (D : FieldData) {e : ℕ}
    (hd : D.q-1 ∣ e) (he : e < D.q^2-1) :
    (D.q-1) * (((e / (D.q-1) : ℕ) : KIndex D).val) = e := by
  have hpos := Nat.sub_pos_of_lt D.one_lt_q
  obtain ⟨k,rfl⟩ := hd
  rw [q_sq_sub_one_eq_mul, mul_comm (D.q+1)] at he
  have hk := Nat.lt_of_mul_lt_mul_left he
  simp [ZMod.val_natCast, hpos, Nat.mod_eq_of_lt hk]

private theorem field_inv_one' {K : Type*} [Field K] : (1 : K)⁻¹ = 1 := inv_one

private theorem ns_decompose (D : FieldData) {r : D.Fq2} (hr : r ≠ 0) (hker : r^(D.q+1)=1) :
    (D.q-1) * (nsIdx D r).val = D.dlog2 r⁻¹ := by
  have hu : r⁻¹ ≠ 0 := inv_ne_zero hr
  have hpow : D.h ^ ((D.q+1) * D.dlog2 r⁻¹) = 1 := by
    rw [mul_comm, pow_mul, h_pow_dlog2 D hu, inv_pow, hker, field_inv_one' (K := D.Fq2)]
  have hd := orderOf_dvd_of_pow_eq_one hpow
  rw [D.h_order] at hd
  change D.q^2-1 ∣ _ at hd
  rw [q_sq_sub_one_eq_mul] at hd
  exact divide_exponent D ((Nat.mul_dvd_mul_iff_left (Nat.succ_pos D.q)).mp hd) (dlog2_lt D hu)

private theorem ns_lift (D : FieldData) {r : D.Fq2} (hr : r ≠ 0) (hker : r^(D.q+1)=1) :
    let w := D.h ^ (nsIdx D r).val
    w / w^D.q = r := by
  let t := (nsIdx D r).val
  let w := D.h^t
  have hw : w ≠ 0 := fq2_pow_ne_zero D (h_ne_zero D) _
  have hh : D.h^((D.q-1)*t) = r⁻¹ := by rw [show (D.q-1)*t=_ from ns_decompose D hr hker, h_pow_dlog2 D (inv_ne_zero hr)]
  have hq := D.one_lt_q
  have hwpow : w^D.q = w * r⁻¹ := by
    change (D.h^t)^D.q = D.h^t * r⁻¹
    rw [← pow_mul, ← hh, ← pow_add]
    congr 1
    have he : D.q = 1 + (D.q-1) := by omega
    calc t * D.q = (1 + (D.q-1)) * t := by rw [mul_comm t, ← he]
      _ = t + (D.q-1)*t := by ring
  change w / w^D.q = r
  rw [hwpow]
  field_simp

private theorem char_decompose (D : FieldData) (γ : D.Lab) (θ : Fiber D γ) :
    (D.q-1) * (charIdx D γ θ).val = (θ.1 - theta0Lab D γ).val := by
  have hz : D.restrLab (θ.1 - theta0Lab D γ) = 0 := by rw [restrLab_sub, θ.2, restrLab_theta0,sub_self]
  exact divide_exponent D ((ZMod.natCast_eq_zero_iff _ _).mp hz) (ZMod.val_lt _)

private theorem charIdx_inj (D : FieldData) (γ : D.Lab) : Function.Injective (charIdx D γ) := by
  intro a b hab
  have hh := congrArg (fun k : KIndex D => (D.q-1)*k.val) hab
  rw [char_decompose, char_decompose] at hh
  exact Subtype.ext (sub_left_inj.mp (ZMod.val_injective _ hh))

private theorem charIdx_surj (D : FieldData) (γ : D.Lab) : Function.Surjective (charIdx D γ) := by
  intro k
  let e := (D.q-1)*k.val
  have hpos := Nat.sub_pos_of_lt D.one_lt_q
  have he : e < D.q^2-1 := by
    rw [q_sq_sub_one_eq_mul, mul_comm (D.q+1)]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt k) hpos
  have hv : ((e : D.Lab2)).val = e := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt he]
  have hzero : D.restrLab (e : D.Lab2) = 0 := by
    change (((e : D.Lab2).val : ℕ) : D.Lab) = 0
    rw [hv, ZMod.natCast_eq_zero_iff]
    exact dvd_mul_right _ _
  refine ⟨⟨theta0Lab D γ + (e : D.Lab2), by rw [restrLab_add,restrLab_theta0,hzero,add_zero]⟩,?_⟩
  change (((((theta0Lab D γ + (e : D.Lab2)) - theta0Lab D γ).val / (D.q - 1) : ℕ) : KIndex D)) = k
  rw [add_sub_cancel_left, hv]
  simp [e,hpos]

private theorem small_log (D : FieldData) (t : KIndex D) :
    D.dlog2 (D.h^t.val) = t.val := by
  have hpos := Nat.sub_pos_of_lt D.one_lt_q
  have ht : t.val < D.q^2-1 := by
    rw [q_sq_sub_one_eq_mul]
    exact (ZMod.val_lt t).trans_le (Nat.le_mul_of_pos_right _ hpos)
  have hn := fq2_pow_ne_zero D (h_ne_zero D) t.val
  exact (dlog2_modEq_of_pow D hn rfl).eq_of_lt_of_lt (dlog2_lt D hn) ht

private theorem ker_phase (D : FieldData) (γ : D.Lab) (θ : Fiber D γ)
    {r : D.Fq2} (hr : r ≠ 0) (hker : r^(D.q+1)=1) :
    FieldData.isqrt (D.q+1) * kerChar D (θ.1 - theta0Lab D γ) r =
      qftModMat (D.q+1) (charIdx D γ θ) (nsIdx D r) := by
  let t := nsIdx D r
  let m := θ.1 - theta0Lab D γ
  have hm : D.restrLab m = 0 := by dsimp [m]; rw [restrLab_sub,θ.2,restrLab_theta0,sub_self]
  have hval : m.val = (D.q-1)*(charIdx D γ θ).val := (char_decompose D γ θ).symm
  have hn := fq2_pow_ne_zero D (h_ne_zero D) t.val
  have hchar : kerChar D m r = D.theta m (D.h^t.val) := by
    conv_lhs => rw [← ns_lift D hr hker]
    exact kerChar_eq_theta D hm hn
  change _ * kerChar D m r = _
  rw [hchar]
  unfold qftModMat FieldData.theta
  simp only [Matrix.of_apply,if_neg hn,small_log,hval]
  push_cast
  congr 1
  congr 1
  have hnq : ((D.q-1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt D.one_lt_q).ne'
  rw [q_sq_sub_one_eq_mul]
  push_cast
  field_simp
  ring

private theorem base_log_inj (D : FieldData) {a b : D.Fq} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : (D.dlog a : D.Lab) = (D.dlog b : D.Lab)) : a=b := by
  have hh := congrArg ZMod.val he
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (dlog_lt D ha), Nat.mod_eq_of_lt (dlog_lt D hb)] at hh
  rw [← gen_pow_dlog D ha, ← gen_pow_dlog D hb, hh]

theorem src_inj (D : FieldData) : Function.Injective (branchSourceIndex D) := by
  rintro ⟨γ,⟨⟨b,r⟩,hr⟩⟩ ⟨γ',⟨⟨b',s⟩,hs⟩⟩ he
  obtain rfl : γ=γ' := congrArg Prod.fst he
  have hh := congrArg Prod.snd he
  change (b=false ∧ ∃ a, a ≠ 0 ∧ r = algebraMap D.Fq D.Fq2 a) ∨
    (b=true ∧ r ≠ 0 ∧ r^(D.q+1)=1) at hr
  change (b'=false ∧ ∃ a, a ≠ 0 ∧ s = algebraMap D.Fq D.Fq2 a) ∨
    (b'=true ∧ s ≠ 0 ∧ s^(D.q+1)=1) at hs
  rcases hr with ⟨rfl,a,ha,rfl⟩ | ⟨rfl,hr0,hr1⟩ <;>
    rcases hs with ⟨rfl,a',ha',rfl⟩ | ⟨rfl,hs0,hs1⟩ <;>
    simp only [branchSourceIndex, Bool.false_eq_true, if_false, if_true, split_coeff,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hh
  · obtain rfl := base_log_inj D ha ha' hh
    rfl
  · have h : nsIdx D r = nsIdx D s := hh
    have h1 := ns_lift D hr0 hr1
    rw [h] at h1
    have hrs : r=s := h1.symm.trans (ns_lift D hs0 hs1)
    subst s
    rfl

theorem freq_inj (D : FieldData) : Function.Injective (branchFrequencyIndex D) := by
  rintro ⟨g,a⟩ ⟨h,b⟩ he
  obtain rfl : g=h := congrArg Prod.fst he
  have hh := congrArg Prod.snd he
  cases a with
  | inl x => cases b <;> simp_all [branchFrequencyIndex]
  | inr x =>
    cases b with
    | inl _ => simp [branchFrequencyIndex] at hh
    | inr y =>
      have hxy := charIdx_inj D g (a₁ := x) (a₂ := y) (Sum.inr.inj hh)
      cases hxy
      rfl

theorem freq_surj (D : FieldData) : Function.Surjective (branchFrequencyIndex D) := by
  rintro ⟨γ,k|k⟩
  · exact ⟨⟨γ,.inl k⟩,rfl⟩
  · obtain ⟨θ,hθ⟩ := charIdx_surj D γ k
    exact ⟨⟨γ,.inr θ⟩,congrArg (fun u : KIndex D => (γ,(.inr u : BranchExponent D))) hθ⟩

def fourier (D : FieldData) : Matrix (D.Lab × BranchExponent D) (D.Lab × BranchExponent D) ℂ :=
  frameMat (sumMat (qftModMat (D.q-1)) (qftModMat (D.q+1)))
def branchMatrix (D : FieldData) : Matrix (BranchPair D) (D.Lab × BranchSrc D) ℂ :=
  Matrix.of fun y x => if h : y.1=x.1 then
    canonMbrCore D x.1 (cast (congrArg (BranchOut D) h) y.2) x.2 else 0

theorem entry (D : FieldData) (hq : 2 < D.q) :
    (fourier D).submatrix (branchFrequencyIndex D) (branchSourceIndex D) = branchMatrix D := by
  ext ⟨g,y⟩ ⟨g',⟨⟨b,r⟩,hr⟩⟩
  by_cases he : g=g'
  · subst g'
    have hv := (canonMbr_Rfix_valid D hq g).1
    change (b=false ∧ ∃ a, a ≠ 0 ∧ r = algebraMap D.Fq D.Fq2 a) ∨
      (b=true ∧ r ≠ 0 ∧ r^(D.q+1)=1) at hr
    rcases hr with ⟨rfl,a,ha,rfl⟩ | ⟨rfl,hr0,hr1⟩
    · have hrow := hv.1 a ha y
      cases y with
      | inl δ =>
        simp only [Matrix.submatrix_apply,fourier,frameMat,branchFrequencyIndex,branchSourceIndex,
          Matrix.of_apply,if_true,Bool.false_eq_true,if_false,sumMat,branchMatrix,canonMbrCore,
          dif_pos,cast_eq,id_eq,split_coeff,hrow]
        simp only [qftModMat, Matrix.of_apply, FieldData.chi, if_neg ha,ZMod.val_natCast,
          Nat.mod_eq_of_lt (dlog_lt D ha), Nat.cast_sub (show 1 ≤ D.q by omega), Nat.cast_one, Nat.mul_comm]
      | inr θ =>
        simp only [Matrix.submatrix_apply, fourier,frameMat,sumMat,branchFrequencyIndex,branchSourceIndex,
          branchMatrix,canonMbrCore,Matrix.of_apply,if_true,Bool.false_eq_true,if_false,dif_pos,cast_eq,id_eq]
        exact hrow.symm
    · have hrow := hv.2 r hr0 hr1 y
      cases y with
      | inl δ =>
        simp only [Matrix.submatrix_apply, fourier,frameMat,sumMat,branchFrequencyIndex,branchSourceIndex,
          branchMatrix,canonMbrCore,Matrix.of_apply,if_true,Bool.false_eq_true,if_false,dif_pos,cast_eq,id_eq]
        exact hrow.symm
      | inr θ =>
        change (fourier D) _ _ = _
        simp only [fourier,frameMat,sumMat,branchFrequencyIndex,branchSourceIndex,Matrix.of_apply,if_true,
          branchMatrix,canonMbrCore,Matrix.submatrix_apply,dif_pos,cast_eq,id_eq,hrow]
        exact (ker_phase D g θ hr0 hr1).symm
  · simp [fourier,frameMat,branchFrequencyIndex,branchSourceIndex,branchMatrix,he]

theorem branch_iso (D : FieldData) (hq : 2 < D.q) :
    (branchMatrix D).conjTranspose * branchMatrix D = 1 := by
  ext ⟨g,x⟩ ⟨h,y⟩
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,branchMatrix,Matrix.of_apply,
    Fintype.sum_sigma,Prod.mk.injEq]
  by_cases he : g=h
  · subst h
    rw [Finset.sum_eq_single g]
    · have hu := congrFun (congrFun (canonMbr_Rfix_valid D hq g).2.2.2.2.2.2.1 x) y
      simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using hu
    · intro k _ hk
      simp [hk]
    · simp
  · rw [if_neg (by simp [he])]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hh : k=g
    · subst k
      simp [he]
    · simp [hh]

end BranchFourier

noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity
namespace BranchFourier
private theorem widthBound : ∃ c : ℕ, ∀ D : FieldData, 2 < D.q →
    D.labW ≤ c * (Nat.log 2 D.q + 2)^c := by
  refine ⟨2,fun D _ => ?_⟩
  have h : D.labW ≤ 2 * (Nat.log 2 D.q + 1) := by
    unfold FieldData.labW
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have hq := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D.q).le
    calc D.q ^ 2 ≤ (2 ^ (Nat.log 2 D.q + 1)) ^ 2 := Nat.pow_le_pow_left hq 2
      _ = 2 ^ (2 * (Nat.log 2 D.q + 1)) := by rw [← pow_mul]; ring_nf
  nlinarith

private theorem code_inj (D : FieldData) :
    Function.Injective (zmodCode D.labW (D.q-1)) := by
  intro x y h
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < D.labW
  · exact congrFun h ⟨k,hk⟩
  · have hp : D.q^2 ≤ 2^D.labW := Nat.le_pow_clog (by decide) _
    have hq := D.one_lt_q
    have hl : D.q ≤ D.q^2 := by nlinarith
    have hm : D.q-1 ≤ 2^D.labW := (Nat.sub_le _ _).trans (hl.trans hp)
    have hb : 2^D.labW ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((ZMod.val_lt x).trans_le (hm.trans hb)),
      Nat.testBit_lt_two_pow ((ZMod.val_lt y).trans_le (hm.trans hb))]

private theorem restrict_computation {P : FieldData → Prop} {u : FieldData → ℕ}
    (h : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, f D.encData = encNat (u D)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (u D) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,fun D _ => he D⟩

private theorem cyclicBlock_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q) branchExponentCode branchExponentCode fourier := by
  let P := fun D : FieldData => 2 < D.q
  have hw := restrict_computation (P := P) fieldWidths_poly.1
  have h₀ := qftModN_uniform (P := P) (fun D => D.q-1) FieldData.labW (by
    intro D hq
    have h := Nat.le_pow_clog (by decide : 1 < 2) (D.q^2)
    have h1 := D.one_lt_q
    change 1 ≤ D.q-1 ∧ D.q-1 ≤ 2^(Nat.clog 2 (D.q^2))
    have : D.q ≤ D.q^2 := by nlinarith
    omega) (by
    obtain ⟨f,hf,he⟩ := qMinusOne_encBin_poly
    exact ⟨f,hf,fun D _ => he D⟩) hw widthBound
  have h₁ := qftModN_uniform (P := P) (fun D => D.q+1) FieldData.labW (by
    intro D hq
    have h := Nat.le_pow_clog (by decide : 1 < 2) (D.q^2)
    have h1 := D.one_lt_q
    change 1 ≤ D.q+1 ∧ D.q+1 ≤ 2^(Nat.clog 2 (D.q^2))
    have : D.q+1 ≤ D.q^2 := by nlinarith
    omega) (by
    obtain ⟨f,hf,he⟩ := branchPlusOrderPoly
    exact ⟨f,hf,fun D _ => he D⟩) hw widthBound
  exact uniformlyImplementsOn_frame (fun D => zmodCode D.labW (D.q-1)) (uniformlyImplementsOn_sum h₀ h₁)
    (fun D _ => code_inj D) hw

private theorem norm_action_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (M : Matrix Y X ℂ) (h : M.conjTranspose * M = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (M.mulVec ψ.ofLp)‖ ≤ ‖ψ‖ := by
  let T := M.toEuclideanLin
  have ht : T.adjoint (T ψ) = ψ := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change WithLp.toLp 2 (M.conjTranspose.mulVec (M.mulVec ψ.ofLp)) = ψ
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hi := LinearMap.adjoint_inner_left T ψ (T ψ)
  rw [ht, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  have hn : ‖ψ‖ ^ 2 = ‖T ψ‖ ^ 2 := by exact_mod_cast hi
  change ‖T ψ‖ ≤ ‖ψ‖
  nlinarith [norm_nonneg ψ, norm_nonneg (T ψ)]


end BranchFourier
open BranchFourier

theorem solution : UniformlyImplementsOn (fun D => 2 < D.q) (fun D => gammaFq2BranchCode D)
    (fun D => branchPairCode D) (fun D => Matrix.of fun (out : BranchPair D) (inp : D.Lab × BranchSrc D) =>
      if h : out.1 = inp.1 then canonMbrCore D inp.1 (cast (congrArg (BranchOut D) h) out.2) inp.2 else 0) := by
  have hres := uniformlyImplementsOn_restrict branchSourceIndex branchFrequencyIndex cyclicBlock_uniform
    (fun D _ => src_inj D) (fun D _ => freq_inj D) (by
      intro D _ _ y hy
      obtain ⟨o,ho⟩ := freq_surj D y
      exact (hy o ho).elim)
  have hmid := uniformlyImplementsOn_eq hres (fun D hq => entry D hq)
  have h1 := uniformlyImplementsOn_seq branchSourceExponent_uniform hmid (by
    intro D _ ψ
    simp)
  have h2 := uniformlyImplementsOn_eq (Φ' := branchMatrix) h1 (fun _ _ => Matrix.mul_one _)
  apply uniformlyImplementsOn_eq (uniformlyImplementsOn_seq h2 branchFrequencyRead_uniform (fun D hq =>
    norm_action_of_iso _ (branch_iso D hq)))
  exact fun D _ => Matrix.one_mul _
