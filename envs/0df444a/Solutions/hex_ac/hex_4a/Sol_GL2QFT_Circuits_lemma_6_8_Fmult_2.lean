-- Prove2me | solution 2 for GL2QFT.Circuits.lemma_6_8_Fmult
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T20:54:35.375491+00:00
-- url     : https://prove2.me/submissions/bd362238-38df-4bd4-8f70-754ab1f5ef2f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_ef.hex_37.Thm_GL2QFT_Circuits_qftModN_uniform
import Theorems.hex_2c.hex_fa.Thm_GL2QFT_Circuits_qMinusOne_encBin_poly
import Theorems.hex_05.hex_4a.Thm_GL2QFT_Circuits_fieldWidths_poly
import Theorems.hex_c4.hex_e0.Thm_GL2QFT_Circuits_uniformlyImplementsOn_controlled
import Theorems.hex_40.hex_42.Thm_GL2QFT_Circuits_uniformlyImplementsOn_restrict
import Theorems.hex_4a.hex_58.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame_right
import Theorems.hex_de.hex_18.Thm_GL2QFT_Circuits_tm2_copyAndRun_polytime
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq

set_option autoImplicit false

noncomputable section

open Classical
open scoped BigOperators Matrix
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

namespace GL2QFT_Fmult_Aux

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

/-! ### Part 1: Finite Field Algebra (`phiFmult` vs `qftModMat (q - 1)`) -/

lemma card_Fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  have hdim : Module.finrank (ZMod D.p) D.Fq = D.r := by
    rw [(AdjoinRoot.powerBasis' D.f_monic).finrank, AdjoinRoot.powerBasis'_dim, D.f_deg]
  have hc := Module.card_eq_pow_finrank (K := ZMod D.p) (V := D.Fq)
  rw [hdim, ZMod.card] at hc
  exact hc

lemma card_Fq2 (D : FieldData) : Fintype.card D.Fq2 = D.q ^ 2 := by
  have hdim : Module.finrank D.Fq D.Fq2 = 2 := by
    rw [(AdjoinRoot.powerBasis' D.F_monic).finrank, AdjoinRoot.powerBasis'_dim, D.F_deg]
  have hc := Module.card_eq_pow_finrank (K := D.Fq) (V := D.Fq2)
  rw [hdim, card_Fq] at hc
  exact hc

lemma algebraMap_gen (D : FieldData) : algebraMap D.Fq D.Fq2 D.gen = D.h ^ (D.q + 1) := by
  unfold FieldData.gen
  have hnorm := @FiniteField.algebraMap_norm_eq_pow D.Fq D.Fq2 _ _ _ _ D.h
  rw [hnorm, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_Fq2, card_Fq]
  have hq : 1 < D.q := D.one_lt_q
  have hsq : D.q ^ 2 - 1 = (D.q + 1) * (D.q - 1) := by
    zify [Nat.le_of_lt hq, show 1 ≤ D.q ^ 2 by nlinarith]
    ring
  rw [hsq, Nat.mul_div_cancel _ (by omega)]

lemma orderOf_gen (D : FieldData) : orderOf D.gen = D.q - 1 := by
  let f : D.Fq →* D.Fq2 := (algebraMap D.Fq D.Fq2).toMonoidHom
  have hf : Function.Injective f := (algebraMap D.Fq D.Fq2).injective
  rw [← orderOf_injective f hf D.gen]
  change orderOf (algebraMap D.Fq D.Fq2 D.gen) = D.q - 1
  rw [algebraMap_gen, orderOf_pow' D.h (by omega), D.h_order]
  change (D.q ^ 2 - 1) / ((D.q ^ 2 - 1).gcd (D.q + 1)) = D.q - 1
  have hq : 1 < D.q := D.one_lt_q
  have hsq : D.q ^ 2 - 1 = (D.q - 1) * (D.q + 1) := by
    zify [Nat.le_of_lt hq, show 1 ≤ D.q ^ 2 by nlinarith]
    ring
  rw [hsq, Nat.gcd_eq_right (dvd_mul_left _ _), Nat.mul_div_cancel _ (by omega)]

lemma gen_ne_zero (D : FieldData) : D.gen ≠ 0 := by
  intro h
  have ho := orderOf_gen D
  rw [h, orderOf_zero] at ho
  have := D.one_lt_q
  omega

lemma dlog_gen_pow (D : FieldData) (d : D.Lab) : D.dlog (D.gen ^ d.val) = d.val := by
  unfold FieldData.dlog
  have hx : ∃ n : ℕ, D.gen ^ n = D.gen ^ d.val := ⟨d.val, rfl⟩
  rw [dif_pos hx]
  have hle : Nat.find hx ≤ d.val := Nat.find_le rfl
  have hspec : D.gen ^ (Nat.find hx) = D.gen ^ d.val := Nat.find_spec hx
  let u : D.Fqˣ := Units.mk0 D.gen (gen_ne_zero D)
  have hu_pow : u ^ (Nat.find hx) = u ^ d.val := by
    apply Units.ext
    simpa [u, Units.val_pow_eq_pow_val] using hspec
  have hu_ord : orderOf u = D.q - 1 := by
    rw [← orderOf_injective (Units.coeHom D.Fq) Units.val_injective u]
    exact orderOf_gen D
  have hmod : Nat.find hx ≡ d.val [MOD orderOf u] := pow_eq_pow_iff_modEq.mp hu_pow
  rw [hu_ord] at hmod
  exact Nat.ModEq.eq_of_lt_of_lt hmod (lt_of_le_of_lt hle (ZMod.val_lt d)) (ZMod.val_lt d)

lemma chi_gen_pow (D : FieldData) (α d : D.Lab) :
    D.chi α (D.gen ^ d.val) =
      Complex.exp (2 * Real.pi * Complex.I * ((d.val * α.val : ℕ) : ℂ) / ((D.q - 1 : ℕ) : ℂ)) := by
  unfold FieldData.chi
  rw [if_neg (pow_ne_zero _ (gen_ne_zero D)), dlog_gen_pow, Nat.mul_comm α.val d.val]

def optEmb (D : FieldData) : Option D.Lab → Bool × D.Lab
  | none => (false, 0)
  | some d => (true, d)

lemma optEmb_injective (D : FieldData) : Function.Injective (optEmb D) := by
  intro a b h
  cases a <;> cases b <;> simp [optEmb] at h ⊢
  exact h

lemma ctrlMat_qft_submatrix_eq_phiFmult (D : FieldData) :
    (ctrlMat 1 (qftModMat (D.q - 1))).submatrix (optEmb D) (optEmb D) = phiFmult D := by
  ext out inp
  cases out with
  | none =>
      cases inp with
      | none => simp [ctrlMat, optEmb, phiFmult]
      | some d => simp [ctrlMat, optEmb, phiFmult]
  | some α =>
      cases inp with
      | none => simp [ctrlMat, optEmb, phiFmult]
      | some d =>
          simp only [Matrix.submatrix_apply, ctrlMat, optEmb, Matrix.of_apply, ↓reduceIte,
            qftModMat, phiFmult, chi_gen_pow]
          congr 1
          simp only [FieldData.isqrt]; push_cast [Nat.cast_sub D.one_lt_q.le]; rfl

lemma two_le_labW (D : FieldData) : 2 ≤ D.labW := by
  unfold FieldData.labW
  have hq : 2 ≤ D.q := D.one_lt_q
  have h4 : 4 ≤ D.q ^ 2 := by nlinarith
  have hclog4 : Nat.clog 2 4 = 2 := by decide
  rw [← hclog4]
  exact Nat.clog_mono_right 2 h4

lemma one_add_labW_le (D : FieldData) : 1 + D.labW ≤ (D.r + 1) * D.labW := by
  have hr := D.hr
  have hw := two_le_labW D
  nlinarith

/-! ### Part 2: `PolyTimeComputable` Width Helpers and `e D` Wire Permutation -/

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
  | [false] => change [] ++ parsePR.run .done [] = []; rw [parsePR_done]; rfl
  | [true] => rfl
  | false :: b :: xs' => change [] ++ parsePR.run .done (b :: xs') = []; rw [parsePR_done]; rfl
  | true :: b :: xs' =>
      change [] ++ ([b] ++ parsePR.run .rStart xs') = b :: parseR xs'
      rw [parsePR_rStart xs']; rfl
termination_by xs.length

lemma parsePR_pStart (xs : List Bool) :
    parsePR.run .pStart xs = encodePair id id ((parseP xs).1, parseR (parseP xs).2) := by
  match xs with
  | [] => rfl
  | [false] => rfl
  | [true] => rfl
  | false :: b :: xs' =>
      change [false] ++ ([] ++ parsePR.run .rStart xs') = quote [] ++ parseR xs'
      rw [parsePR_rStart xs']; rfl
  | true :: b :: xs' =>
      change [] ++ ([true, b] ++ parsePR.run .pStart xs') =
        quote (b :: (parseP xs').1) ++ parseR (parseP xs').2
      rw [parsePR_pStart xs']; rfl
termination_by xs.length

lemma parseP_fst_length (xs : List Bool) : (parseP xs).1.length ≤ xs.length := by
  match xs with
  | [] => simp [parseP]
  | [_] => simp [parseP]
  | false :: _ :: _ => simp [parseP]
  | true :: b :: xs' =>
      have ih := parseP_fst_length xs'
      simp only [parseP, List.length_cons]; omega
termination_by xs.length

lemma parseP_encBin_bits (bs tail : List Bool) :
    parseP ((bs.flatMap (fun β => [true, β]) ++ [false, false]) ++ tail) = (bs, tail) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simpa [List.flatMap_cons, List.append_assoc, parseP] using congrArg (fun p => (b :: p.1, p.2)) ih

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

lemma pVal_encData_append (D : FieldData) (tail : List Bool) :
    pVal (D.encData ++ tail) = D.p := by
  unfold pVal FieldData.encData
  simp only [List.append_assoc]
  rw [parseP_encBin, Word.value_bits]

lemma rVal_encData_append (D : FieldData) (tail : List Bool) :
    rVal (D.encData ++ tail) = D.r := by
  unfold rVal FieldData.encData
  simp only [List.append_assoc]
  rw [parseP_encBin, parseR_encBin, Word.value_bits]

lemma flatMap_encBin_length (ls : List ℕ) (g : ℕ → ℕ) :
    ls.length ≤ (ls.flatMap fun j => LocalHamiltonian.encBin (g j)).length := by
  induction ls with
  | nil => simp
  | cons x ls ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, LocalHamiltonian.encBin] at ih ⊢
      omega

lemma r_le_encData_length (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h := flatMap_encBin_length (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  rw [List.length_range] at h
  simp only [List.length_append]
  omega

lemma pVal_bits_length (xs : List Bool) : (pVal xs).bits.length ≤ xs.length :=
  (Word.bits_value_length (parseP xs).1).trans (parseP_fst_length xs)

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

@[fun_prop] theorem nat_size_poly : Automatic.Poly Nat.size := ⟨PolyProgram.natSize⟩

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

lemma powStep_fold_eq (ls : List Bool) (p2 r acc : ℕ) :
    ls.foldl (fun st a => powStep st a) (p2, r, acc) =
      (p2, r - ls.length, acc * p2 ^ min r ls.length) := by
  induction ls generalizing r acc with
  | nil => simp
  | cons a ls ih =>
      simp only [List.foldl_cons, List.length_cons]
      cases r with
      | zero =>
          have h0 : powStep (p2, 0, acc) a = (p2, 0, acc) := rfl
          rw [h0]; simpa using ih 0 acc
      | succ r' =>
          have h1 : powStep (p2, r' + 1, acc) a = (p2, r', acc * p2) := by simp [powStep]
          rw [h1, ih r' (acc * p2)]
          have hmin : min (r' + 1) (ls.length + 1) = min r' ls.length + 1 := by omega
          rw [hmin, pow_succ']; simp [mul_assoc]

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
        rw [h0]; have h := ih st; exact ⟨h.1, h.2.1, h.2.2.trans (by nlinarith)⟩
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
  have hN_list : (encodeList encodeBool as).length ≤ N := by simp only [N, encodePair_length]; omega
  have hN_st : (encodePair Nat.bits (encodePair Nat.bits Nat.bits) st).length ≤ N := by
    simp only [N, encodePair_length]; omega
  have hst1 : st.1.bits.length ≤ N := by
    have h0 : st.1.bits.length ≤ (encodePair Nat.bits (encodePair Nat.bits Nat.bits) st).length := by
      simp only [encodePair_length]; omega
    exact h0.trans hN_st
  have hmul : pre.length * st.1.bits.length ≤ N ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (hpre.trans hN_list) hst1
  change (encodePair Nat.bits (encodePair Nat.bits Nat.bits) (pre.foldl (fun s a => powStep s a) st)).length ≤
    (X + X ^ 2).eval N
  simp only [eval_add, eval_X, eval_pow, encodePair_length, hb.1]
  have h_res22 := hb.2.2
  simp only [encodePair_length] at hN_st
  omega

@[fun_prop] theorem powFold_poly :
    Automatic.Poly (fun x : List Bool × (ℕ × (ℕ × ℕ)) => x.1.foldl (fun s a => powStep s a) x.2) :=
  ⟨powFoldProg⟩

def q2Raw (xs : List Bool) : ℕ :=
  (xs.foldl (fun s a => powStep s a) (pVal xs * pVal xs, rVal xs, 1)).2.2

@[fun_prop] theorem q2Raw_poly : Automatic.Poly q2Raw := by
  unfold q2Raw
  exact Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd
    (Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd
      (Automatic.Poly.comp powFold_poly
        (Automatic.Poly.pair Automatic.Poly.identity
          (Automatic.Poly.pair
            (Automatic.Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Automatic.Poly.nat_mul
              (Automatic.Poly.pair pVal_poly pVal_poly))
            (Automatic.Poly.pair rVal_poly (Automatic.Poly.const 1))))))

lemma q2Raw_eq (xs : List Bool) : q2Raw xs = (pVal xs * pVal xs) ^ min (rVal xs) xs.length := by
  unfold q2Raw; rw [powStep_fold_eq, one_mul]

lemma q2Raw_encData_append (D : FieldData) (tail : List Bool) :
    q2Raw (D.encData ++ tail) = D.q ^ 2 := by
  have hle : D.r ≤ (D.encData ++ tail).length :=
    (r_le_encData_length D).trans (by simp [List.length_append])
  rw [q2Raw_eq, pVal_encData_append, rVal_encData_append, min_eq_left hle]
  unfold FieldData.q; ring

lemma clog_two_eq_pred_size (n : ℕ) : Nat.clog 2 n = (n - 1).size := by
  cases n with
  | zero => simp
  | succ m =>
      apply le_antisymm
      · rw [Nat.clog_le_iff_le_pow (by decide), Nat.succ_le_iff]; exact Nat.lt_size_self m
      · rw [Nat.size_le, ← Nat.succ_le_iff]; exact Nat.le_pow_clog (by decide) (m + 1)

def labWRaw (xs : List Bool) : ℕ := (q2Raw xs - 1).size

@[fun_prop] theorem labWRaw_poly : Automatic.Poly labWRaw := by
  unfold labWRaw
  exact Automatic.Poly.comp nat_size_poly
    (Automatic.Poly.comp Automatic.Poly.nat_sub (Automatic.Poly.pair q2Raw_poly (Automatic.Poly.const 1)))

lemma labWRaw_encData_append (D : FieldData) (tail : List Bool) :
    labWRaw (D.encData ++ tail) = D.labW := by
  unfold labWRaw FieldData.labW
  rw [q2Raw_encData_append, clog_two_eq_pred_size]

def rCap (xs : List Bool) : ℕ := if rVal xs ≤ xs.length then rVal xs else xs.length

@[fun_prop] theorem rCap_poly : Automatic.Poly rCap := by
  unfold rCap
  exact Automatic.Poly.ite_prop
    (Automatic.Poly.nat_le_comp rVal_poly Automatic.Poly.list_length)
    rVal_poly Automatic.Poly.list_length

lemma rCap_encData_append (D : FieldData) (tail : List Bool) :
    rCap (D.encData ++ tail) = D.r := by
  unfold rCap
  have hle : D.r ≤ (D.encData ++ tail).length :=
    (r_le_encData_length D).trans (by simp [List.length_append])
  rw [rVal_encData_append, if_pos hle]

lemma labWRaw_le (xs : List Bool) : labWRaw xs ≤ 2 * xs.length ^ 2 := by
  unfold labWRaw
  rw [Nat.size_le, q2Raw_eq]
  have hp : pVal xs < 2 ^ xs.length := by
    have h1 := Nat.lt_size_self (pVal xs)
    have h2 : (pVal xs).size ≤ xs.length := by rw [← Nat.size_eq_bits_len]; exact pVal_bits_length xs
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) h2)
  have hp2 : pVal xs * pVal xs < 2 ^ (2 * xs.length) := by
    rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hp hp
  have hpow : (pVal xs * pVal xs) ^ min (rVal xs) xs.length ≤ (2 ^ (2 * xs.length)) ^ xs.length := by
    cases hmin : min (rVal xs) xs.length with
    | zero => rw [pow_zero]; exact Nat.one_le_pow _ _ (Nat.pow_pos (by decide))
    | succ k =>
        have hk : k + 1 ≤ xs.length := by rw [← hmin]; exact min_le_right _ _
        exact (Nat.pow_le_pow_left hp2.le _).trans
          (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) hk)
  have hexp : (2 ^ (2 * xs.length)) ^ xs.length = 2 ^ (2 * xs.length ^ 2) := by
    rw [← pow_mul, sq, mul_assoc]
  rw [hexp] at hpow
  have hpos : 0 < 2 ^ (2 * xs.length ^ 2) := Nat.pow_pos (by decide)
  omega

def fuelList3 (c : ℕ) (xs : List Bool) : List Bool :=
  let xs1 := true :: xs
  let xs2 := xs1.flatMap (fun _ => xs1)
  let xs3 := xs2.flatMap (fun _ => xs1)
  xs3.flatMap (fun _ => List.replicate c true)

@[fun_prop] theorem fuelList3_poly (c : ℕ) : Automatic.Poly (fuelList3 c) := by
  unfold fuelList3; fun_prop

lemma fuelList3_length (c : ℕ) (xs : List Bool) :
    (fuelList3 c xs).length = c * (xs.length + 1) ^ 3 := by
  unfold fuelList3
  simp only [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
    List.length_cons, List.length_replicate]
  ring

def repStep (st : ℕ × List Bool) (_ : Bool) : ℕ × List Bool :=
  if st.1 = 0 then st else (st.1 - 1, true :: st.2)

@[fun_prop] theorem repStep_poly :
    Automatic.Poly (fun x : (ℕ × List Bool) × Bool => repStep x.1 x.2) := by
  unfold repStep
  exact Automatic.Poly.ite_prop
    (Automatic.Poly.nat_eq_comp
      (Automatic.Poly.comp (f := Prod.fst) Automatic.Poly.fst Automatic.Poly.fst)
      (Automatic.Poly.const 0))
    (by fun_prop) (by fun_prop)

lemma repStep_fold_eq (ls : List Bool) (k : ℕ) (acc : List Bool) :
    ls.foldl (fun st a => repStep st a) (k, acc) =
      (k - ls.length, List.replicate (min k ls.length) true ++ acc) := by
  induction ls generalizing k acc with
  | nil => simp
  | cons a ls ih =>
      simp only [List.foldl_cons, List.length_cons]
      cases k with
      | zero =>
          have h0 : repStep (0, acc) a = (0, acc) := rfl
          rw [h0]; simpa using ih 0 acc
      | succ k' =>
          have h1 : repStep (k' + 1, acc) a = (k', true :: acc) := by simp [repStep]
          rw [h1, ih k' (true :: acc)]
          have hmin : min (k' + 1) (ls.length + 1) = min k' ls.length + 1 := by omega
          rw [hmin, List.replicate_succ', List.append_assoc, List.singleton_append]
          simp [Nat.succ_sub_succ_eq_sub]

noncomputable def repFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (encodePair Nat.bits (encodeList encodeBool)))
      (encodePair Nat.bits (encodeList encodeBool))
      (fun x : List Bool × (ℕ × List Bool) => x.1.foldl (fun st a => repStep st a) x.2) := by
  refine PolyProgram.listFoldLinear repStep_poly.program false 1 (fun st a => ?_)
  by_cases hz : st.1 = 0
  · simp only [repStep, hz, ↓reduceIte]; omega
  · simp only [repStep, hz, ↓reduceIte]
    change (encodePair Nat.bits (encodeList encodeBool) (st.1 - 1, true :: st.2)).length ≤
      (encodePair Nat.bits (encodeList encodeBool) st).length + 1 * (2 * (encodeBool a).length + 1)
    have hm := NatBinary.length_mono (Nat.sub_le st.1 1)
    simp only [encodePair_length, EncodedList.cons_length, encodeBool, List.length_cons,
      List.length_nil]
    omega

@[fun_prop] theorem repFold_poly :
    Automatic.Poly (fun x : List Bool × (ℕ × List Bool) => x.1.foldl (fun st a => repStep st a) x.2) :=
  ⟨repFoldProg⟩

lemma encNat_poly_of_bound (g : List Bool → ℕ) (hg : Automatic.Poly g) (c : ℕ)
    (hbnd : ∀ xs : List Bool, g xs ≤ c * (xs.length + 1) ^ 3) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ xs : List Bool, f xs = encNat (g xs) := by
  let fn : List Bool → List Bool := fun xs =>
    ((fuelList3 c xs).foldl (fun st d => repStep st d) (g xs, [false])).2
  have hpoly : Automatic.Poly fn := by
    unfold fn
    exact Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd
      (Automatic.Poly.comp repFold_poly
        (Automatic.Poly.pair (fuelList3_poly c) (Automatic.Poly.pair hg (Automatic.Poly.const [false]))))
  let P : PolyProgram id id fn :=
    (BooleanLists.packProgram.comp hpoly.program).comp BooleanLists.unpackProgram
  refine ⟨fn, ⟨P.stock⟩, fun xs => ?_⟩
  dsimp only [fn]
  rw [repStep_fold_eq, min_eq_left (by rw [fuelList3_length]; exact hbnd xs)]
  rfl

lemma hw_one_add_labW_poly :
    ∃ fw : Str → Str, PolyTimeComputable fw ∧ ∀ D : FieldData, fw D.encData = encNat (1 + D.labW) := by
  let g : List Bool → ℕ := fun xs => 1 + labWRaw xs
  have hg : Automatic.Poly g := by unfold g; fun_prop
  obtain ⟨f, hf, heq⟩ := encNat_poly_of_bound g hg 3 (fun xs => by
    have hlab := labWRaw_le xs
    have h2 : (xs.length + 1) ^ 2 ≤ (xs.length + 1) ^ 3 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    have h1 : 1 ≤ (xs.length + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hsq : xs.length ^ 2 ≤ (xs.length + 1) ^ 3 :=
      (Nat.pow_le_pow_left (Nat.le_succ _) 2).trans h2
    dsimp only [g]; omega)
  refine ⟨f, hf, fun D => ?_⟩
  rw [heq D.encData]
  have hD := labWRaw_encData_append D []
  simp only [List.append_nil] at hD
  dsimp only [g]
  rw [hD]

lemma hbw_pad_poly :
    ∃ fb : Str → Str, PolyTimeComputable fb ∧
      ∀ D : FieldData, fb D.encData = encNat ((D.r + 1) * D.labW - (1 + D.labW)) := by
  let g : List Bool → ℕ := fun xs => (rCap xs + 1) * labWRaw xs - (1 + labWRaw xs)
  have hg : Automatic.Poly g := by unfold g; fun_prop
  obtain ⟨f, hf, heq⟩ := encNat_poly_of_bound g hg 3 (fun xs => by
    have hlab : labWRaw xs ≤ 2 * (xs.length + 1) ^ 2 :=
      (labWRaw_le xs).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_succ _) 2))
    have hrc : rCap xs + 1 ≤ xs.length + 1 := by unfold rCap; split_ifs <;> omega
    have hmul : (rCap xs + 1) * labWRaw xs ≤ 2 * (xs.length + 1) ^ 3 := by
      calc (rCap xs + 1) * labWRaw xs ≤ (xs.length + 1) * (2 * (xs.length + 1) ^ 2) :=
            Nat.mul_le_mul hrc hlab
        _ = 2 * (xs.length + 1) ^ 3 := by ring
    dsimp only [g]; omega)
  refine ⟨f, hf, fun D => ?_⟩
  rw [heq D.encData]
  have hlab := labWRaw_encData_append D []
  have hrc := rCap_encData_append D []
  simp only [List.append_nil] at hlab hrc
  dsimp only [g]
  rw [hlab, hrc]

/-! ### Wire equivalence `e D` and its `PolyTimeComputable` circuit mapper -/

def eNat (W i : ℕ) : ℕ :=
  if i = 0 then 0
  else if i < W then i + W
  else if i < 2 * W then i + 1 - W
  else i

def eInvNat (W j : ℕ) : ℕ :=
  if j = 0 then 0
  else if j ≤ W then j + W - 1
  else if j < 2 * W then j - W
  else j

lemma eNat_lt (W i : ℕ) (hW : 2 ≤ W) (hi : i < 2 * W) : eNat W i < 2 * W := by
  unfold eNat
  split_ifs <;> omega

lemma eNat_lt_mul (W R i : ℕ) (hW : 2 ≤ W) (hR : 1 ≤ R) (hi : i < (R + 1) * W) :
    eNat W i < (R + 1) * W := by
  have h2W : 2 * W ≤ (R + 1) * W := Nat.mul_le_mul_right W (by omega)
  by_cases hlt : i < 2 * W
  · exact lt_of_lt_of_le (eNat_lt W i hW hlt) h2W
  · unfold eNat
    split_ifs <;> omega

lemma eInvNat_lt_mul (W R j : ℕ) (hW : 2 ≤ W) (hR : 1 ≤ R) (hj : j < (R + 1) * W) :
    eInvNat W j < (R + 1) * W := by
  have h2W : 2 * W ≤ (R + 1) * W := Nat.mul_le_mul_right W (by omega)
  unfold eInvNat
  split_ifs <;> omega

lemma eInvNat_eNat (W i : ℕ) (hW : 2 ≤ W) : eInvNat W (eNat W i) = i := by
  unfold eNat eInvNat
  split_ifs <;> omega

lemma eNat_eInvNat (W j : ℕ) (hW : 2 ≤ W) : eNat W (eInvNat W j) = j := by
  unfold eNat eInvNat
  split_ifs <;> omega

def wireEquiv (D : FieldData) : Fin ((D.r + 1) * D.labW) ≃ Fin ((D.r + 1) * D.labW) where
  toFun i := ⟨eNat D.labW i.val, eNat_lt_mul D.labW D.r i.val (two_le_labW D) D.hr i.isLt⟩
  invFun j := ⟨eInvNat D.labW j.val, eInvNat_lt_mul D.labW D.r j.val (two_le_labW D) D.hr j.isLt⟩
  left_inv i := Fin.ext (eInvNat_eNat D.labW i.val (two_le_labW D))
  right_inv j := Fin.ext (eNat_eInvNat D.labW j.val (two_le_labW D))

@[fun_prop] theorem list_reverse_poly {α : Type} [Automatic.Coding α] [Inhabited α] :
    Automatic.Poly (List.reverse : List α → List α) :=
  ⟨PolyProgram.listReverse Automatic.enc default⟩

def dropStep (st : Bool × (Bool × (ℕ × List Bool))) (b : Bool) : Bool × (Bool × (ℕ × List Bool)) :=
  if st.2.2.1 = 0 then (st.1, (st.2.1, (0, b :: st.2.2.2)))
  else if !st.1 then (true, (b, (st.2.2.1, st.2.2.2)))
  else (false, (false, (if st.2.1 then st.2.2.1 else st.2.2.1 - 1, st.2.2.2)))

@[fun_prop] theorem dropStep_poly :
    Automatic.Poly (fun x : (Bool × (Bool × (ℕ × List Bool))) × Bool => dropStep x.1 x.2) := by
  unfold dropStep
  fun_prop

abbrev DropAcc := Bool × (Bool × (ℕ × List Bool))
abbrev ebDrop : DropAcc → List Bool :=
  encodePair encodeBool (encodePair encodeBool (encodePair Nat.bits (encodeList encodeBool)))

noncomputable def dropFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) ebDrop) ebDrop
      (fun x : List Bool × DropAcc => x.1.foldl dropStep x.2) := by
  refine PolyProgram.listFoldLinear dropStep_poly.program false 3 (fun st b => ?_)
  change (ebDrop (dropStep st b)).length ≤ (ebDrop st).length + 3 * (2 * (encodeBool b).length + 1)
  by_cases hz : st.2.2.1 = 0
  · cases h1 : st.1 <;> cases h2 : st.2.1 <;>
      simp [dropStep, hz, h1, h2, ebDrop, encodePair_length, EncodedList.cons_length, encodeBool] <;>
      omega
  · have hsub : (st.2.2.1 - 1).bits.length ≤ st.2.2.1.bits.length :=
      NatBinary.length_mono (Nat.sub_le _ _)
    cases h1 : st.1 <;> cases h2 : st.2.1 <;>
      (simp [dropStep, hz, h1, h2, ebDrop, encodePair_length, encodeBool]; try omega)

@[fun_prop] theorem dropFold_poly :
    Automatic.Poly (fun x : List Bool × DropAcc => x.1.foldl dropStep x.2) := ⟨dropFoldProg⟩

def dropEncData (xs : List Bool) : List Bool :=
  (xs.foldl dropStep (false, (false, (6 * rCap xs + 3, [])))).2.2.2.reverse

@[fun_prop] theorem dropEncData_poly : Automatic.Poly dropEncData := by
  unfold dropEncData
  exact Automatic.Poly.comp list_reverse_poly
    (Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd
      (Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd
        (Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd
          (Automatic.Poly.comp dropFold_poly
            (Automatic.Poly.pair Automatic.Poly.identity
              (Automatic.Poly.pair (Automatic.Poly.const false)
                (Automatic.Poly.pair (Automatic.Poly.const false)
                  (Automatic.Poly.pair (by fun_prop) (Automatic.Poly.const [])))))))))

lemma dropStep_encBin_bits (bs : List Bool) (k : ℕ) :
    (bs.flatMap (fun β => [true, β]) ++ [false, false]).foldl dropStep
      (false, (false, (k + 1, []))) = (false, (false, (k, []))) := by
  induction bs with
  | nil => simp [dropStep]
  | cons b bs ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]
      have hstep : dropStep (dropStep (false, (false, (k + 1, []))) true) b =
          (false, (false, (k + 1, []))) := by
        simp [dropStep]
      change (bs.flatMap (fun β => [true, β]) ++ [false, false]).foldl dropStep
        (dropStep (dropStep (false, (false, (k + 1, []))) true) b) = _
      rw [hstep, ih]

lemma dropStep_encBin (m k : ℕ) :
    (LocalHamiltonian.encBin m).foldl dropStep (false, (false, (k + 1, []))) =
      (false, (false, (k, []))) :=
  dropStep_encBin_bits m.bits k

lemma dropStep_flatMap_encBin {α : Type*} (ls : List α) (g : α → ℕ) (k : ℕ) :
    (ls.flatMap (fun x => LocalHamiltonian.encBin (g x))).foldl dropStep
      (false, (false, (k + ls.length, []))) = (false, (false, (k, []))) := by
  induction ls generalizing k with
  | nil => simp
  | cons x ls ih =>
      simp only [List.flatMap_cons, List.length_cons, List.foldl_append]
      rw [show k + (ls.length + 1) = (k + ls.length) + 1 by omega, dropStep_encBin]
      exact ih k

lemma dropStep_tail (tail revOut : List Bool) :
    tail.foldl dropStep (false, (false, (0, revOut))) =
      (false, (false, (0, tail.reverse ++ revOut))) := by
  induction tail generalizing revOut with
  | nil => simp
  | cons b tail ih =>
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      have hs : dropStep (false, (false, (0, revOut))) b = (false, (false, (0, b :: revOut))) := by
        simp [dropStep]
      rw [hs, ih]

lemma dropEncData_encData_append (D : FieldData) (tail : List Bool) :
    dropEncData (D.encData ++ tail) = tail := by
  unfold dropEncData
  rw [rCap_encData_append]
  unfold FieldData.encData
  simp only [List.append_assoc, List.foldl_append]
  rw [show 6 * D.r + 3 = (6 * D.r + 2) + 1 by omega, dropStep_encBin]
  rw [show 6 * D.r + 2 = (6 * D.r + 1) + 1 by omega, dropStep_encBin]
  have hf := dropStep_flatMap_encBin (List.range (D.r + 1)) (fun j => (D.f.coeff j).val) (5 * D.r)
  rw [List.length_range, show 5 * D.r + (D.r + 1) = 6 * D.r + 1 by omega] at hf
  rw [hf]
  have hF : ((List.range 3).flatMap fun j => (List.range D.r).flatMap fun l =>
      LocalHamiltonian.encBin (D.digit (D.F.coeff j) l)).foldl dropStep (false, (false, (5 * D.r, []))) =
      (false, (false, (2 * D.r, []))) := by
    have hlen : (List.range 3) = [0, 1, 2] := by decide
    rw [hlen]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_append]
    have h0 := dropStep_flatMap_encBin (List.range D.r) (fun l => D.digit (D.F.coeff 0) l) (4 * D.r)
    have h1 := dropStep_flatMap_encBin (List.range D.r) (fun l => D.digit (D.F.coeff 1) l) (3 * D.r)
    have h2 := dropStep_flatMap_encBin (List.range D.r) (fun l => D.digit (D.F.coeff 2) l) (2 * D.r)
    rw [List.length_range] at h0 h1 h2
    rw [show 5 * D.r = 4 * D.r + D.r by omega, h0, show 4 * D.r = 3 * D.r + D.r by omega, h1,
      show 3 * D.r = 2 * D.r + D.r by omega, h2]
  rw [hF]
  have hh : ((List.range 2).flatMap fun j => (List.range D.r).flatMap fun l =>
      LocalHamiltonian.encBin (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff j) l)).foldl
      dropStep (false, (false, (2 * D.r, []))) = (false, (false, (0, []))) := by
    have hlen : (List.range 2) = [0, 1] := by decide
    rw [hlen]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_append]
    have h0 := dropStep_flatMap_encBin (List.range D.r)
      (fun l => D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff 0) l) D.r
    have h1 := dropStep_flatMap_encBin (List.range D.r)
      (fun l => D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff 1) l) 0
    rw [List.length_range] at h0 h1
    rw [Nat.zero_add] at h1
    rw [show 2 * D.r = D.r + D.r by omega, h0, h1]
  rw [hh, dropStep_tail]
  simp

def splitNatStep (st : ℕ × List ℕ) (b : Bool) : ℕ × List ℕ :=
  if b then (st.1 + 1, st.2) else (0, st.1 :: st.2)

@[fun_prop] theorem splitNatStep_poly :
    Automatic.Poly (fun x : (ℕ × List ℕ) × Bool => splitNatStep x.1 x.2) := by
  unfold splitNatStep; fun_prop

lemma splitNatStep_fold_bound (pre : List Bool) (st : ℕ × List ℕ) :
    let res := pre.foldl splitNatStep st
    res.1 ≤ st.1 + pre.length ∧ res.2.length ≤ st.2.length + pre.length ∧
      ∀ n ∈ res.2, n ≤ st.1 + pre.length ∨ n ∈ st.2 := by
  induction pre generalizing st with
  | nil => simp; intro n hn; right; exact hn
  | cons b pre ih =>
      simp only [List.foldl_cons, List.length_cons]
      have ih' := ih (splitNatStep st b)
      unfold splitNatStep at ih' ⊢
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.mem_cons] at ih' ⊢
        refine ⟨by omega, by omega, fun n hn => ?_⟩
        rcases ih'.2.2 n hn with h | (rfl | h)
        · left; omega
        · left; omega
        · right; exact h
      · simp only [↓reduceIte] at ih' ⊢
        refine ⟨by omega, by omega, fun n hn => ?_⟩
        rcases ih'.2.2 n hn with h | h
        · left; omega
        · right; exact h

noncomputable def splitNatFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (encodePair Nat.bits (encodeList Nat.bits)))
      (encodePair Nat.bits (encodeList Nat.bits))
      (fun x : List Bool × (ℕ × List ℕ) => x.1.foldl splitNatStep x.2) := by
  refine PolyProgram.listFold splitNatStep_poly.program false (5 * X ^ 2 + 12 * X + 10)
    (fun ts st pre suf he => ?_)
  have hb := splitNatStep_fold_bound pre st
  set res := pre.foldl splitNatStep st
  let L := (encodePair (encodeList encodeBool) (encodePair Nat.bits (encodeList Nat.bits)) (ts, st)).length
  have hpre : pre.length ≤ L := by
    have h1 : pre.length ≤ ts.length := by rw [he, List.length_append]; omega
    have h2 := h1.trans (EncodedList.length_le encodeBool ts)
    simp only [L, encodePair_length]; omega
  have hst1 : st.1.bits.length ≤ L := by simp only [L, encodePair_length]; omega
  have hst2_len : st.2.length ≤ L := by
    have h := EncodedList.length_le Nat.bits st.2
    simp only [L, encodePair_length]; omega
  have hst2_mem : ∀ n ∈ st.2, n.bits.length ≤ L := fun n hn => by
    have h := EncodedList.member_length Nat.bits st.2 n hn
    simp only [L, encodePair_length]; omega
  have hst1_val : st.1 ≤ 2 ^ L := by
    have h := NatBinary.le_two_pow_length st.1
    exact h.trans (Nat.pow_le_pow_right (by decide) hst1)
  have hres1_len : res.1.bits.length ≤ L + 2 := by
    apply NatBinary.length_le_height
    have hpre2 : pre.length ≤ 2 ^ L := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hpre)
    calc res.1 ≤ st.1 + pre.length := hb.1
      _ ≤ 2 ^ L + 2 ^ L := Nat.add_le_add hst1_val hpre2
      _ = 2 ^ (L + 1) := by ring
  have hmem_len : ∀ n ∈ res.2, n.bits.length ≤ L + 2 := fun n hn => by
    rcases hb.2.2 n hn with hle | hmem
    · apply NatBinary.length_le_height
      have hpre2 : pre.length ≤ 2 ^ L := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hpre)
      calc n ≤ st.1 + pre.length := hle
        _ ≤ 2 ^ L + 2 ^ L := Nat.add_le_add hst1_val hpre2
        _ = 2 ^ (L + 1) := by ring
    · exact (hst2_mem n hmem).trans (by omega)
  have hlist := EncodedList.length_bound Nat.bits res.2 (L + 2) hmem_len
  have hres2_len : res.2.length ≤ 2 * L := by omega
  have hlist2 : (encodeList Nat.bits res.2).length ≤ (2 * L) * (2 * (L + 2) + 1) :=
    hlist.trans (Nat.mul_le_mul_right _ hres2_len)
  change (encodePair Nat.bits (encodeList Nat.bits) res).length ≤
    (5 * X ^ 2 + 12 * X + 10).eval L
  simp only [encodePair_length, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
  nlinarith

@[fun_prop] theorem splitNatFold_poly :
    Automatic.Poly (fun x : List Bool × (ℕ × List ℕ) => x.1.foldl splitNatStep x.2) := ⟨splitNatFoldProg⟩

def splitEncNats (ts : List Bool) : List ℕ :=
  (ts.foldl splitNatStep (0, [])).2.reverse

@[fun_prop] theorem splitEncNats_poly : Automatic.Poly splitEncNats := by
  have h1 : Automatic.Poly (fun ts : List Bool => List.foldl splitNatStep (0, []) ts) :=
    Automatic.Poly.comp (f := fun x : List Bool × (ℕ × List ℕ) => x.1.foldl splitNatStep x.2)
      (g := fun ts : List Bool => (ts, (0, [])))
      splitNatFold_poly
      (Automatic.Poly.pair Automatic.Poly.identity (Automatic.Poly.const (0, [])))
  have h2 : Automatic.Poly (fun ts : List Bool => (List.foldl splitNatStep (0, []) ts).2) :=
    Automatic.Poly.comp (f := fun p : ℕ × List ℕ => p.2)
      (g := fun ts : List Bool => List.foldl splitNatStep (0, []) ts)
      Automatic.Poly.snd h1
  unfold splitEncNats
  exact Automatic.Poly.comp (f := List.reverse)
    (g := fun ts : List Bool => (List.foldl splitNatStep (0, []) ts).2)
    list_reverse_poly h2

lemma splitNatStep_encNat (k : ℕ) (acc : List ℕ) :
    (encNat k).foldl splitNatStep (0, acc) = (0, k :: acc) := by
  have hones : ∀ m a, (List.replicate m true).foldl splitNatStep (a, acc) = (a + m, acc) := by
    intro m
    induction m with
    | zero => intro a; simp
    | succ m ih =>
        intro a
        rw [List.replicate_succ, List.foldl_cons]
        have hs : splitNatStep (a, acc) true = (a + 1, acc) := rfl
        rw [hs, ih (a + 1)]
        congr 1; omega
  rw [encNat, List.foldl_append, hones k 0, Nat.zero_add]
  rfl

lemma splitEncNats_encNat_flatMap (ns : List ℕ) :
    splitEncNats (ns.flatMap encNat) = ns := by
  unfold splitEncNats
  have hfold : ∀ acc, (ns.flatMap encNat).foldl splitNatStep (0, acc) = (0, ns.reverse ++ acc) := by
    induction ns with
    | nil => intro acc; simp
    | cons n ns ih =>
        intro acc
        simp only [List.flatMap_cons, List.foldl_append, splitNatStep_encNat, List.reverse_cons,
          List.append_assoc, List.singleton_append]
        exact ih (n :: acc)
  rw [hfold [], List.append_nil, List.reverse_reverse]

def mapNatsStep (x : (ℕ × (ℕ × (Bool × List ℕ))) × ℕ) : ℕ × (ℕ × (Bool × List ℕ)) :=
  let W := x.1.1
  let ph := x.1.2.1
  let rem := x.1.2.2.1
  let acc := x.1.2.2.2
  let n := x.2
  if ph = 0 then (W, (1, (false, n :: acc)))
  else if ph = 1 then (W, (2, (false, n :: acc)))
  else if ph = 2 then (W, (3, (decide (n = 4), n :: acc)))
  else if rem then (W, (3, (false, eInvNat W n :: acc)))
  else (W, (2, (false, eInvNat W n :: acc)))

@[fun_prop] theorem mapNatsStep_poly : Automatic.Poly mapNatsStep := by
  unfold mapNatsStep eInvNat
  fun_prop

lemma mapNatsStep_fold_bound (pre : List ℕ) (st : ℕ × (ℕ × (Bool × List ℕ))) :
    let res := pre.foldl (fun s n => mapNatsStep (s, n)) st
    res.1 = st.1 ∧ res.2.1 ≤ max st.2.1 3 ∧ res.2.2.2.length ≤ st.2.2.2.length + pre.length ∧
      ∀ m ∈ res.2.2.2, m ∈ st.2.2.2 ∨ ∃ n ∈ pre, m ≤ n + st.1 := by
  induction pre generalizing st with
  | nil => simp
  | cons a pre ih =>
      have ih' := ih (mapNatsStep (st, a))
      have h1 : (mapNatsStep (st, a)).1 = st.1 := by
        unfold mapNatsStep; dsimp only; split_ifs <;> rfl
      have hph : (mapNatsStep (st, a)).2.1 ≤ 3 := by
        unfold mapNatsStep; dsimp only; split_ifs <;> dsimp only <;> omega
      have h2 : (mapNatsStep (st, a)).2.2.2.length ≤ st.2.2.2.length + 1 := by
        unfold mapNatsStep; dsimp only; split_ifs <;> simp
      have h3 : ∀ m ∈ (mapNatsStep (st, a)).2.2.2, m ∈ st.2.2.2 ∨ m ≤ a + st.1 := by
        intro m hm
        unfold mapNatsStep at hm
        dsimp only at hm
        by_cases hp0 : st.2.1 = 0
        · simp [hp0] at hm; rcases hm with rfl | hm <;> [right; left] <;> omega
        · by_cases hp1 : st.2.1 = 1
          · simp [hp1] at hm; rcases hm with rfl | hm <;> [right; left] <;> omega
          · by_cases hp2 : st.2.1 = 2
            · simp [hp2] at hm; rcases hm with rfl | hm <;> [right; left] <;> omega
            · cases hrem : st.2.2.1 <;> simp [hp0, hp1, hp2, hrem] at hm <;>
                rcases hm with rfl | hm
              · right; unfold eInvNat; split_ifs <;> omega
              · left; exact hm
              · right; unfold eInvNat; split_ifs <;> omega
              · left; exact hm
      rw [h1] at ih'
      have ih_ph : (pre.foldl (fun s n => mapNatsStep (s, n)) (mapNatsStep (st, a))).2.1 ≤ max st.2.1 3 :=
        le_trans ih'.2.1 (by omega)
      refine ⟨ih'.1, ih_ph, ih'.2.2.1.trans (by simp only [List.length_cons]; omega), fun m hm => ?_⟩
      rcases ih'.2.2.2 m hm with hm0 | ⟨n, hn, hmn⟩
      · rcases h3 m hm0 with h0 | ha
        · left; exact h0
        · right; exact ⟨a, List.mem_cons_self, ha⟩
      · right; exact ⟨n, List.mem_cons_of_mem a hn, hmn⟩

abbrev MapAcc := ℕ × (ℕ × (Bool × List ℕ))
abbrev ebMap : MapAcc → List Bool :=
  encodePair Nat.bits (encodePair Nat.bits (encodePair encodeBool (encodeList Nat.bits)))

noncomputable def mapNatsFoldProg :
    PolyProgram (encodePair (encodeList Nat.bits) ebMap) ebMap
      (fun x : List ℕ × MapAcc => x.1.foldl (fun s n => mapNatsStep (s, n)) x.2) := by
  refine PolyProgram.listFold mapNatsStep_poly.program 0 (5 * X ^ 2 + 16 * X + 20)
    (fun ns st pre suf he => ?_)
  have hb := mapNatsStep_fold_bound pre st
  set res := pre.foldl (fun s n => mapNatsStep (s, n)) st
  let L := (encodePair (encodeList Nat.bits) ebMap (ns, st)).length
  have hpre : pre.length ≤ L := by
    have h1 : (encodeList Nat.bits pre).length ≤ (encodeList Nat.bits ns).length := by
      rw [he, EncodedList.append, List.length_append]; omega
    have h2 := (EncodedList.length_le Nat.bits pre).trans h1
    simp only [L, encodePair_length]; omega
  have hst1 : st.1.bits.length ≤ L := by simp only [L, ebMap, encodePair_length]; omega
  have hst2_ph : st.2.1.bits.length ≤ L := by simp only [L, ebMap, encodePair_length]; omega
  have hst2_len : st.2.2.2.length ≤ L := by
    have h := EncodedList.length_le Nat.bits st.2.2.2
    simp only [L, ebMap, encodePair_length]; omega
  have hst2_mem : ∀ m ∈ st.2.2.2, m.bits.length ≤ L := fun m hm => by
    have h := EncodedList.member_length Nat.bits st.2.2.2 m hm
    simp only [L, ebMap, encodePair_length]; omega
  have hpre_mem : ∀ n ∈ pre, n.bits.length ≤ L := fun n hn => by
    have h1 := EncodedList.member_length Nat.bits pre n hn
    have h2 : (encodeList Nat.bits pre).length ≤ (encodeList Nat.bits ns).length := by
      rw [he, EncodedList.append, List.length_append]; omega
    simp only [L, encodePair_length]; omega
  have hmem_len : ∀ m ∈ res.2.2.2, m.bits.length ≤ L + 2 := fun m hm => by
    rcases hb.2.2.2 m hm with hm0 | ⟨n, hn, hmn⟩
    · exact (hst2_mem m hm0).trans (by omega)
    · have hadd := NatBinary.add_length n st.1
      have hmono := NatBinary.length_mono hmn
      have hnL := hpre_mem n hn
      omega
  have hlist := EncodedList.length_bound Nat.bits res.2.2.2 (L + 2) hmem_len
  have hres2_len : res.2.2.2.length ≤ 2 * L := by omega
  have hlist2 : (encodeList Nat.bits res.2.2.2).length ≤ (2 * L) * (2 * (L + 2) + 1) :=
    hlist.trans (Nat.mul_le_mul_right _ hres2_len)
  have hph_len : res.2.1.bits.length ≤ L + 2 := by
    have hmax : res.2.1 ≤ max st.2.1 3 := hb.2.1
    rcases le_or_gt st.2.1 3 with hle3 | hgt3
    · have hres_le3 : res.2.1 ≤ 3 := by omega
      have hres_bits : res.2.1.bits.length ≤ 3 :=
        NatBinary.length_le_height (by omega : res.2.1 ≤ 2 ^ 2)
      have hL1 : 1 ≤ L := by simp only [L, ebMap, encodePair_length]; omega
      omega
    · have : res.2.1 ≤ st.2.1 := by omega
      exact (NatBinary.length_mono this).trans (by omega)
  change (ebMap res).length ≤ (5 * X ^ 2 + 16 * X + 20).eval L
  simp only [ebMap, encodePair_length, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X,
    encodeBool, List.length_singleton, hb.1]
  nlinarith

@[fun_prop] theorem mapNatsFold_poly :
    Automatic.Poly (fun x : List ℕ × MapAcc => x.1.foldl (fun s n => mapNatsStep (s, n)) x.2) :=
  ⟨mapNatsFoldProg⟩

def mapNatsFun (W : ℕ) (ns : List ℕ) : List ℕ :=
  (ns.foldl (fun s n => mapNatsStep (s, n)) (W, (0, (false, [])))).2.2.2.reverse

@[fun_prop] theorem mapNatsFun_poly :
    Automatic.Poly (fun x : ℕ × List ℕ => mapNatsFun x.1 x.2) := by
  unfold mapNatsFun
  exact Automatic.Poly.comp list_reverse_poly
    (Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd
      (Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd
        (Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd
          (Automatic.Poly.comp mapNatsFold_poly
            (Automatic.Poly.pair Automatic.Poly.snd
              (Automatic.Poly.pair Automatic.Poly.fst
                (Automatic.Poly.const (0, (false, [])))))))))

def instrNats {m : ℕ} : Instr m → List ℕ
  | .h i => [0, i.val]
  | .s i => [1, i.val]
  | .t i => [2, i.val]
  | .x i => [3, i.val]
  | .cnot i j _ => [4, i.val, j.val]

lemma encInstr_eq_flatMap {m : ℕ} (ins : Instr m) :
    encInstr ins = (instrNats ins).flatMap encNat := by
  cases ins <;> simp [encInstr, instrNats, List.append_assoc]

lemma encLayer_eq_flatMap {m : ℕ} (c : List (Instr m)) :
    encNat m ++ encLayer c = ([m, c.length] ++ (c.map instrNats).flatten).flatMap encNat := by
  unfold encLayer encStr
  rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]
  congr 1
  congr 1
  · simp
  · induction c with
    | nil => simp
    | cons ins c ih =>
        simp only [List.map_cons, List.flatten_cons, List.flatMap_append, encInstr_eq_flatMap, ih]

lemma mapNatsFun_circ (W m : ℕ) (c : List (Instr m))
    (e : Fin m ≃ Fin m)
    (he : ∀ i : Fin m, (e i).val = eInvNat W i.val) :
    mapNatsFun W ([m, c.length] ++ (c.map instrNats).flatten) =
      [m, c.length] ++ ((mapCirc e.toEmbedding c).map instrNats).flatten := by
  unfold mapNatsFun
  have hinit :
      ([m, c.length] ++ (c.map instrNats).flatten).foldl
        (fun s n => mapNatsStep (s, n)) (W, (0, (false, []))) =
      ((c.map instrNats).flatten).foldl (fun s n => mapNatsStep (s, n))
        (W, (2, (false, [c.length, m]))) := by
    simp [mapNatsStep]
  rw [hinit]
  have hc : ∀ (cs : List (Instr m)) (acc : List ℕ),
      ((cs.map instrNats).flatten).foldl (fun s n => mapNatsStep (s, n)) (W, (2, (false, acc))) =
      (W, (2, (false, (((mapCirc e.toEmbedding cs).map instrNats).flatten).reverse ++ acc))) := by
    intro cs
    induction cs with
    | nil => intro acc; simp [mapCirc]
    | cons ins cs ih =>
        intro acc
        simp only [List.map_cons, List.flatten_cons, List.foldl_append, mapCirc,
          List.reverse_append, List.append_assoc]
        have hins : (instrNats ins).foldl (fun s n => mapNatsStep (s, n)) (W, (2, (false, acc))) =
            (W, (2, (false, (instrNats (mapInstr e.toEmbedding ins)).reverse ++ acc))) := by
          cases ins with
          | h i =>
              simp [instrNats, mapInstr, mapNatsStep, he i]
          | s i =>
              simp [instrNats, mapInstr, mapNatsStep, he i]
          | t i =>
              simp [instrNats, mapInstr, mapNatsStep, he i]
          | x i =>
              simp [instrNats, mapInstr, mapNatsStep, he i]
          | cnot i j hij =>
              simp [instrNats, mapInstr, mapNatsStep, he i, he j]
        rw [hins]
        exact ih _
  rw [hc c [c.length, m]]
  simp [mapCirc, List.append_assoc]

def encNatBounded (p : List Bool × ℕ) : List Bool :=
  (p.1.foldl repStep (p.2, [false])).2

@[fun_prop] theorem encNatBounded_poly : Automatic.Poly encNatBounded := by
  unfold encNatBounded
  exact Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd
    (Automatic.Poly.comp repFold_poly
      (Automatic.Poly.pair Automatic.Poly.fst (Automatic.Poly.pair Automatic.Poly.snd (Automatic.Poly.const [false]))))

lemma encNatBounded_eq (tail : List Bool) (n : ℕ) (hn : n ≤ tail.length) :
    encNatBounded (tail, n) = encNat n := by
  unfold encNatBounded
  rw [repStep_fold_eq, min_eq_left hn]
  rfl

def wireEquivExt (D : FieldData) (m : ℕ) (hm : (D.r + 1) * D.labW ≤ m) : Fin m ≃ Fin m where
  toFun i := ⟨eNat D.labW i.val, by
    by_cases hi : i.val < (D.r + 1) * D.labW
    · exact lt_of_lt_of_le (eNat_lt_mul D.labW D.r i.val (two_le_labW D) D.hr hi) hm
    · have h2W : 2 * D.labW ≤ (D.r + 1) * D.labW := Nat.mul_le_mul_right _ (by have := D.hr; omega)
      unfold eNat; split_ifs <;> omega⟩
  invFun j := ⟨eInvNat D.labW j.val, by
    by_cases hj : j.val < (D.r + 1) * D.labW
    · exact lt_of_lt_of_le (eInvNat_lt_mul D.labW D.r j.val (two_le_labW D) D.hr hj) hm
    · have h2W : 2 * D.labW ≤ (D.r + 1) * D.labW := Nat.mul_le_mul_right _ (by have := D.hr; omega)
      unfold eInvNat; split_ifs <;> omega⟩
  left_inv i := Fin.ext (eInvNat_eNat D.labW i.val (two_le_labW D))
  right_inv j := Fin.ext (eNat_eInvNat D.labW j.val (two_le_labW D))

def wireMapPairFun (p : Str × Str) : Str :=
  let W := labWRaw p.1
  let tail := p.2
  let ns := splitEncNats tail
  let ns' := mapNatsFun W ns
  ns'.flatMap (fun n => encNatBounded (tail, n))

@[fun_prop] theorem wireMapPairFun_poly : Automatic.Poly wireMapPairFun := by
  unfold wireMapPairFun
  let pW : Automatic.Poly (fun p : Str × Str => labWRaw p.1) :=
    Automatic.Poly.comp (f := labWRaw) labWRaw_poly Automatic.Poly.fst
  let pns : Automatic.Poly (fun p : Str × Str => splitEncNats p.2) :=
    Automatic.Poly.comp (f := splitEncNats) splitEncNats_poly Automatic.Poly.snd
  let pns' : Automatic.Poly (fun p : Str × Str => mapNatsFun (labWRaw p.1) (splitEncNats p.2)) :=
    Automatic.Poly.comp (f := fun x : ℕ × List ℕ => mapNatsFun x.1 x.2) mapNatsFun_poly (Automatic.Poly.pair pW pns)
  exact Automatic.Poly.list_flatMap
    (Automatic.Poly.comp (f := encNatBounded) encNatBounded_poly
      (Automatic.Poly.pair (α := (Str × Str) × ℕ)
        (Automatic.Poly.comp (Automatic.Poly.snd (α := Str) (β := Str))
          (Automatic.Poly.fst (α := Str × Str) (β := ℕ)))
        (Automatic.Poly.snd (α := Str × Str) (β := ℕ))))
    pns'

lemma encNat_length (n : ℕ) : (encNat n).length = n + 1 := by
  simp [encNat]

lemma nat_le_flatMap_encNat_length (n : ℕ) (ns : List ℕ) (hn : n ∈ ns) :
    n ≤ (ns.flatMap encNat).length := by
  induction ns with
  | nil => simp at hn
  | cons a ns ih =>
      simp only [List.mem_cons, List.flatMap_cons, List.length_append, encNat_length] at hn ⊢
      rcases hn with rfl | hn
      · omega
      · have := ih hn; omega

lemma wireMapPairFun_spec (D : FieldData) (k m : ℕ) (hm : (D.r + 1) * D.labW ≤ m) (c : List (Instr m)) :
    wireMapPairFun (D.encData ++ encNat k, encNat m ++ encLayer c) =
      encNat m ++ encLayer (mapCirc (wireEquivExt D m hm).symm.toEmbedding c) := by
  set tail := encNat m ++ encLayer c
  dsimp only [wireMapPairFun]
  rw [labWRaw_encData_append]
  have htail : tail = ([m, c.length] ++ (c.map instrNats).flatten).flatMap encNat :=
    encLayer_eq_flatMap c
  rw [htail, splitEncNats_encNat_flatMap]
  rw [mapNatsFun_circ D.labW m c (wireEquivExt D m hm).symm (fun _ => rfl)]
  have hlen_bound : ∀ n ∈ [m, c.length] ++ ((mapCirc (wireEquivExt D m hm).symm.toEmbedding c).map instrNats).flatten,
      n ≤ tail.length := by
    intro n hn
    have hw : m ≤ tail.length := by
      rw [htail]; exact nat_le_flatMap_encNat_length _ _ (by simp)
    simp only [List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map, mapCirc] at hn
    rcases hn with (rfl | rfl | hn) | ⟨l, ⟨ins, _, rfl⟩, hn⟩
    · rw [htail]; exact nat_le_flatMap_encNat_length _ _ (by simp)
    · rw [htail]; exact nat_le_flatMap_encNat_length _ _ (by simp)
    · simp at hn
    · cases ins with
      | h i | s i | t i | x i =>
          simp only [instrNats, List.mem_cons, List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl
          · have h4le : 4 ≤ (D.r + 1) * D.labW := by
              have := two_le_labW D; have := D.hr; nlinarith
            omega
          · exact le_trans i.isLt.le hw
      | cnot i j hij =>
          simp only [instrNats, List.mem_cons, List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl | rfl
          · have h4le : 4 ≤ (D.r + 1) * D.labW := by
              have := two_le_labW D; have := D.hr; nlinarith
            omega
          · exact le_trans i.isLt.le hw
          · exact le_trans j.isLt.le hw
  have hmap : ([m, c.length] ++ ((mapCirc (wireEquivExt D m hm).symm.toEmbedding c).map instrNats).flatten).flatMap
        (fun n => encNatBounded (tail, n)) =
      ([m, c.length] ++ ((mapCirc (wireEquivExt D m hm).symm.toEmbedding c).map instrNats).flatten).flatMap encNat := by
    set ls := [m, c.length] ++ ((mapCirc (wireEquivExt D m hm).symm.toEmbedding c).map instrNats).flatten
    have hcongr : ∀ (l : List ℕ), (∀ n ∈ l, n ≤ tail.length) →
        l.flatMap (fun n => encNatBounded (tail, n)) = l.flatMap encNat := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a as ih =>
          simp only [List.flatMap_cons]
          rw [encNatBounded_eq tail a (hl a List.mem_cons_self),
            ih (fun x hx => hl x (List.mem_cons_of_mem a hx))]
    exact hcongr ls hlen_bound
  rw [htail] at hmap
  have hlen_map : (mapCirc (wireEquivExt D m hm).symm.toEmbedding c).length = c.length := by simp [mapCirc]
  have henc := encLayer_eq_flatMap (mapCirc (wireEquivExt D m hm).symm.toEmbedding c)
  rw [hlen_map] at henc
  rw [hmap, ← henc]

abbrev QuoteSt := (Bool × Bool) × (List Bool × List Bool)

def splitQuoteStep (st : QuoteSt) (b : Bool) : QuoteSt :=
  if st.1.1 then ((true, false), (st.2.1, b :: st.2.2))
  else if st.1.2 then ((false, false), (b :: st.2.1, st.2.2))
  else if b then ((false, true), (st.2.1, st.2.2))
  else ((true, false), (st.2.1, st.2.2))

@[fun_prop] theorem splitQuoteStep_poly : Automatic.Poly (fun x : QuoteSt × Bool => splitQuoteStep x.1 x.2) := by
  unfold splitQuoteStep; fun_prop

@[fun_prop] theorem splitQuoteFold_poly :
    Automatic.Poly (fun x : List Bool × QuoteSt => x.1.foldl splitQuoteStep x.2) := by
  refine ⟨PolyProgram.listFoldLinear splitQuoteStep_poly.program false 3 (fun st b => ?_)⟩
  change (Automatic.enc (splitQuoteStep st b)).length ≤
    (Automatic.enc st).length + 3 * (2 * (Automatic.enc b).length + 1)
  cases h1 : st.1.1 <;> cases h2 : st.1.2 <;> cases hb : b <;>
    simp [splitQuoteStep, h1, h2, Automatic.enc, Automatic.Coding.encode, encodePair_length,
      EncodedList.cons_length, encodeBool] <;> omega

@[fun_prop] theorem splitQuoteFold_poly_comp {α : Type} [Automatic.Coding α]
    {xs : α → List Bool} {init : α → QuoteSt} (hxs : Automatic.Poly xs) (hi : Automatic.Poly init) :
    Automatic.Poly (fun a => (xs a).foldl splitQuoteStep (init a)) :=
  Automatic.Poly.comp (f := fun p : List Bool × QuoteSt => p.1.foldl splitQuoteStep p.2)
    splitQuoteFold_poly (Automatic.Poly.pair hxs hi)

def splitQuote (s : List Bool) : List Bool × List Bool :=
  let res := s.foldl splitQuoteStep ((false, false), ([], []))
  (res.2.1.reverse, res.2.2.reverse)

@[fun_prop] theorem splitQuote_poly : Automatic.Poly splitQuote := by
  unfold splitQuote; fun_prop

lemma splitQuoteStep_tail (tail revHead revTail : List Bool) :
    tail.foldl splitQuoteStep ((true, false), (revHead, revTail)) =
      ((true, false), (revHead, tail.reverse ++ revTail)) := by
  induction tail generalizing revTail with
  | nil => simp
  | cons b tail ih =>
      simp only [List.foldl_cons, splitQuoteStep, ↓reduceIte, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact ih (b :: revTail)

lemma splitQuoteStep_head (xs ys revHead : List Bool) :
    ((xs.flatMap fun b => [true, b]) ++ [false] ++ ys).foldl splitQuoteStep ((false, false), (revHead, [])) =
      ((true, false), (xs.reverse ++ revHead, ys.reverse)) := by
  induction xs generalizing revHead with
  | nil =>
      simp only [List.flatMap_nil, List.nil_append, List.cons_append, List.foldl_cons,
        splitQuoteStep, Bool.false_eq_true, ↓reduceIte, List.reverse_nil]
      simpa using splitQuoteStep_tail ys revHead []
  | cons b xs ih =>
      simp only [List.flatMap_cons, List.cons_append, List.foldl_cons, splitQuoteStep,
        Bool.false_eq_true, ↓reduceIte]
      simpa [List.reverse_cons, List.append_assoc] using ih (b :: revHead)

lemma splitQuote_flatMap_eq (xs ys : List Bool) :
    splitQuote ((xs.flatMap fun b => [true, b]) ++ [false] ++ ys) = (xs, ys) := by
  unfold splitQuote
  rw [splitQuoteStep_head]
  simp

private lemma polyTime_pair_with_input {f : Str → Str} {g : Str × Str → Str}
    (hf : PolyTimeComputable f) (hg : Automatic.Poly g) :
    PolyTimeComputable (fun x => g (x, f x)) := by
  have hcopy : PolyTimeComputable (fun xs => (xs.flatMap fun b => [true, b]) ++ [false] ++ f xs) :=
    GL2QFT.Circuits.tm2_copyAndRun_polytime hf
  have hcomp_poly : Automatic.Poly (fun z => g (splitQuote z)) :=
    Automatic.Poly.comp hg splitQuote_poly
  let Pcomp : PolyProgram id id (fun z => g (splitQuote z)) :=
    (BooleanLists.packProgram.comp hcomp_poly.program).comp BooleanLists.unpackProgram
  rcases hcopy with ⟨M1⟩
  rcases Turing.TM2ComputableInPolyTime.comp_of_polytime M1 Pcomp.stock with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun xs => by
      have h := M.outputsFun xs
      dsimp only [Function.comp_def] at h
      rwa [splitQuote_flatMap_eq] at h
  }⟩

noncomputable def permVec {m : ℕ} (e : Fin m ≃ Fin m) (v : EuclideanSpace ℂ (Qubits m)) :
    EuclideanSpace ℂ (Qubits m) :=
  WithLp.toLp 2 (fun q => v.ofLp (fun i => q (e.symm i)))

lemma norm_permVec {m : ℕ} (e : Fin m ≃ Fin m) (v : EuclideanSpace ℂ (Qubits m)) :
    ‖permVec e v‖ = ‖v‖ := by
  have hsq : ‖permVec e v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let eqv : Qubits m ≃ Qubits m :=
      { toFun := fun q i => q (e.symm i)
        invFun := fun q i => q (e i)
        left_inv := fun q => funext fun i => by simp
        right_inv := fun q => funext fun i => by simp }
    exact Fintype.sum_equiv eqv _ _ fun q => by simp [permVec, eqv]
  have hn1 : 0 ≤ ‖permVec e v‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith

lemma permVec_sub {m : ℕ} (e : Fin m ≃ Fin m) (u v : EuclideanSpace ℂ (Qubits m)) :
    permVec e (u - v) = permVec e u - permVec e v := by
  apply WithLp.ofLp_injective; funext q; rfl

lemma permVec_embedVec {X : Type} [Fintype X] {m : ℕ} (e : Fin m ≃ Fin m)
    (code : X → Qubits m) (ψ : EuclideanSpace ℂ X) :
    permVec e (embedVec code ψ) = embedVec (fun x i => code x (e i)) ψ := by
  apply WithLp.ofLp_injective; funext q
  simp only [permVec, embedVec, WithLp.ofLp_toLp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hiff : (code x = fun i => q (e.symm i)) ↔ ((fun i => code x (e i)) = q) := by
    constructor
    · intro h; funext i; have hi := congrFun h (e i); simpa using hi
    · intro h; funext i; have hi := congrFun h (e.symm i); simpa using hi
  simp [hiff]

lemma circUnitary_mapCirc_entry {m : ℕ} (e' : Fin m ≃ Fin m) (c : List (Instr m)) (y z : Qubits m) :
    circUnitary (mapCirc e'.toEmbedding c) y z = circUnitary c (fun i => y (e' i)) (fun i => z (e' i)) := by
  have hemb : ∀ {k : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin m) (a b : Qubits m),
      embedOp M (w.trans e'.toEmbedding) a b = embedOp M w (fun i => a (e' i)) (fun i => b (e' i)) := by
    intro k M w a b
    simp only [embedOp, Matrix.of_apply]
    have hiff : (∀ x : Fin m, x ∉ Set.range (w.trans e'.toEmbedding) → a x = b x) ↔
        (∀ u : Fin m, u ∉ Set.range w → a (e' u) = b (e' u)) := by
      constructor
      · intro h u hu
        apply h (e' u)
        rintro ⟨t, ht⟩
        exact hu ⟨t, e'.injective ht⟩
      · intro h x hx
        have h1 := h (e'.symm x) (fun ⟨t, ht⟩ => hx ⟨t, by simp [Function.Embedding.trans_apply, ht]⟩)
        simpa using h1
    rw [if_congr hiff rfl rfl]
    rfl
  have hins : ∀ (ins : Instr m) (a b : Qubits m),
      embedOp (instrApp (mapInstr e'.toEmbedding ins)).gate.mat (instrApp (mapInstr e'.toEmbedding ins)).wires a b =
        embedOp (instrApp ins).gate.mat (instrApp ins).wires (fun i => a (e' i)) (fun i => b (e' i)) := by
    intro ins a b
    cases ins with
    | h i =>
        have hw : wire1 (e' i) = (wire1 i).trans e'.toEmbedding := by ext t; fin_cases t; rfl
        dsimp only [mapInstr, instrApp]
        exact (congrArg (fun w : Fin 1 ↪ Fin m => embedOp (Gate.ofMatrix1 hadamard).mat w a b) hw).trans
          (hemb (Gate.ofMatrix1 hadamard).mat (wire1 i) a b)
    | s i =>
        have hw : wire1 (e' i) = (wire1 i).trans e'.toEmbedding := by ext t; fin_cases t; rfl
        dsimp only [mapInstr, instrApp]
        exact (congrArg (fun w : Fin 1 ↪ Fin m => embedOp (Gate.ofMatrix1 phaseS).mat w a b) hw).trans
          (hemb (Gate.ofMatrix1 phaseS).mat (wire1 i) a b)
    | t i =>
        have hw : wire1 (e' i) = (wire1 i).trans e'.toEmbedding := by ext t; fin_cases t; rfl
        dsimp only [mapInstr, instrApp]
        exact (congrArg (fun w : Fin 1 ↪ Fin m => embedOp (Gate.ofMatrix1 gateT).mat w a b) hw).trans
          (hemb (Gate.ofMatrix1 gateT).mat (wire1 i) a b)
    | x i =>
        have hw : wire1 (e' i) = (wire1 i).trans e'.toEmbedding := by ext t; fin_cases t; rfl
        dsimp only [mapInstr, instrApp]
        exact (congrArg (fun w : Fin 1 ↪ Fin m => embedOp (Gate.ofMatrix1 pauliX).mat w a b) hw).trans
          (hemb (Gate.ofMatrix1 pauliX).mat (wire1 i) a b)
    | cnot i j hij =>
        have hw : wire2 (e' i) (e' j) (fun h => hij (e'.injective h)) = (wire2 i j hij).trans e'.toEmbedding := by
          ext t; fin_cases t <;> rfl
        dsimp only [mapInstr, instrApp]
        exact (congrArg (fun w : Fin 2 ↪ Fin m => embedOp (Gate.ofMatrix2 cnot).mat w a b) hw).trans
          (hemb (Gate.ofMatrix2 cnot).mat (wire2 i j hij) a b)
  have hprod : ∀ (cs : List (Instr m)) (a b : Qubits m),
      ((cs.map (mapInstr e'.toEmbedding)).map fun x => embedOp (instrApp x).gate.mat (instrApp x).wires).prod a b =
      (cs.map fun x => embedOp (instrApp x).gate.mat (instrApp x).wires).prod (fun i => a (e' i)) (fun i => b (e' i)) := by
    intro cs
    induction cs with
    | nil =>
        intro a b
        simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
        have hiff : (a = b) ↔ ((fun i => a (e' i)) = fun i => b (e' i)) := by
          constructor
          · intro h; subst h; rfl
          · intro h; funext i; have hi := congrFun h (e'.symm i); simpa using hi
        simp [hiff]
    | cons ins cs ih =>
        intro a b
        simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
        let eqv : Qubits m ≃ Qubits m :=
          { toFun := fun q i => q (e' i)
            invFun := fun q i => q (e'.symm i)
            left_inv := fun q => funext fun i => by simp
            right_inv := fun q => funext fun i => by simp }
        exact Fintype.sum_equiv eqv _ _ fun q => by
          rw [hins ins a q, ih q b]
          rfl
  have hc := hprod c.reverse y z
  dsimp only [circUnitary, Circuit.unitary, mapCirc]
  simp only [List.map_reverse, List.map_map, Function.comp_def] at hc ⊢
  exact hc

lemma act_circUnitary_mapCirc_perm {m : ℕ} (e : Fin m ≃ Fin m) (c : List (Instr m))
    (v : EuclideanSpace ℂ (Qubits m)) :
    act (circUnitary (mapCirc e.symm.toEmbedding c)) (permVec e v) = permVec e (act (circUnitary c) v) := by
  apply WithLp.ofLp_injective; funext y
  change ∑ z : Qubits m, circUnitary (mapCirc e.symm.toEmbedding c) y z * (permVec e v).ofLp z =
    ∑ z : Qubits m, circUnitary c (fun i => y (e.symm i)) z * v.ofLp z
  let eqv : Qubits m ≃ Qubits m :=
    { toFun := fun q i => q (e.symm i)
      invFun := fun q i => q (e i)
      left_inv := fun q => funext fun i => by simp
      right_inv := fun q => funext fun i => by simp }
  exact Fintype.sum_equiv eqv _ _ fun z => by
    rw [circUnitary_mapCirc_entry e.symm c y z]
    rfl

lemma padTo_wireEquivExt (D : FieldData) (m : ℕ) (hm : (D.r + 1) * D.labW ≤ m)
    (s : Qubits ((D.r + 1) * D.labW)) (j : Fin m) :
    padTo m (fun i => s (wireEquiv D i)) j = padTo m s (wireEquivExt D m hm j) := by
  by_cases hj : j.val < (D.r + 1) * D.labW
  · have hlt : (wireEquiv D ⟨j.val, hj⟩).val < (D.r + 1) * D.labW := (wireEquiv D ⟨j.val, hj⟩).isLt
    have hext : (wireEquivExt D m hm j).val = (wireEquiv D ⟨j.val, hj⟩).val := by
      dsimp only [wireEquivExt, wireEquiv]; rfl
    simp only [padTo, dif_pos hj]
    rw [dif_pos (hext ▸ hlt)]
    congr 1
  · have hext : wireEquivExt D m hm j = j := by
      apply Fin.ext
      have h2W : 2 * D.labW ≤ (D.r + 1) * D.labW := Nat.mul_le_mul_right _ (by have := D.hr; omega)
      simp only [wireEquivExt, Equiv.coe_fn_mk, eNat]
      split_ifs <;> omega
    rw [hext]
    simp only [padTo, dif_neg hj]

lemma concrete_wireEquiv_ui {P : FieldData → Prop} {X Y : FieldData → Type}
    [∀ D, Fintype (X D)] [∀ D, Fintype (Y D)]
    {cin cout : ∀ D, _ → Qubits ((D.r + 1) * D.labW)}
    {Φ : ∀ D, Matrix (Y D) (X D) ℂ}
    (h : UniformlyImplementsOn P cin cout Φ) :
    UniformlyImplementsOn P (fun D x i => cin D x (wireEquiv D i))
      (fun D y i => cout D y (wireEquiv D i)) Φ := by
  rcases h with ⟨wires, circ, f₀, c_bnd, hf₀_poly, hf₀_eq, hlen, himp⟩
  refine ⟨wires,
    fun D k => if hP : P D then mapCirc (wireEquivExt D (wires D k) (himp D hP k).1).symm.toEmbedding (circ D k) else circ D k,
    fun xs => wireMapPairFun (xs, f₀ xs),
    c_bnd, polyTime_pair_with_input hf₀_poly wireMapPairFun_poly, ?_, ?_, ?_⟩
  · intro D hP k
    have hm : (D.r + 1) * D.labW ≤ wires D k := (himp D hP k).1
    dsimp only
    rw [dif_pos hP, hf₀_eq D hP k]
    exact wireMapPairFun_spec D k (wires D k) hm (circ D k)
  · intro D hP k
    dsimp only
    rw [dif_pos hP, mapCirc, List.length_map]
    exact hlen D hP k
  · intro D hP k
    obtain ⟨hin, hout, hImp⟩ := himp D hP k
    refine ⟨hin, hout, fun ψ => ?_⟩
    dsimp only
    rw [dif_pos hP]
    let e := wireEquivExt D (wires D k) hin
    have hcin_eq : (fun x => padTo (wires D k) (fun i => cin D x (wireEquiv D i))) =
        (fun x i => padTo (wires D k) (cin D x) (e i)) := by
      funext x j; exact padTo_wireEquivExt D (wires D k) hin (cin D x) j
    have hcout_eq : (fun y => padTo (wires D k) (fun i => cout D y (wireEquiv D i))) =
        (fun y i => padTo (wires D k) (cout D y) (e i)) := by
      funext y j; exact padTo_wireEquivExt D (wires D k) hin (cout D y) j
    rw [hcin_eq, hcout_eq, ← permVec_embedVec e, ← permVec_embedVec e,
      act_circUnitary_mapCirc_perm e, ← permVec_sub, norm_permVec]
    exact hImp ψ

/-! ### Part 3: Final Assembly of `lemma_6_8_Fmult` -/

lemma qftModN_qSubOne :
    UniformlyImplementsOn (fun _ => True)
      (fun D => zmodCode D.labW (D.q - 1))
      (fun D => zmodCode D.labW (D.q - 1))
      (fun D => qftModMat (D.q - 1)) := by
  obtain ⟨fN, hfN_poly, hfN_eq⟩ := GL2QFT.Circuits.qMinusOne_encBin_poly
  obtain ⟨fW, hfW_poly, hfW_eq⟩ := GL2QFT.Circuits.fieldWidths_poly.1
  refine GL2QFT.Circuits.qftModN_uniform (P := fun _ => True) (fun D => D.q - 1) (fun D => D.labW)
    (fun D _ => ?_)
    ⟨fN, hfN_poly, fun D _ => hfN_eq D⟩
    ⟨fW, hfW_poly, fun D _ => hfW_eq D⟩
    ⟨2, fun D _ => ?_⟩
  · have hq : 1 < D.q := D.one_lt_q
    have hpow : D.q ^ 2 ≤ 2 ^ D.labW := Nat.le_pow_clog (by norm_num) _
    have hq2 : D.q ≤ D.q ^ 2 := by nlinarith
    omega
  · have hlt : D.q < 2 ^ (Nat.log 2 D.q + 1) := Nat.lt_pow_succ_log_self (by norm_num) D.q
    have hsq : D.q ^ 2 < 2 ^ (2 * Nat.log 2 D.q + 2) := by
      calc D.q ^ 2 < (2 ^ (Nat.log 2 D.q + 1)) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
        _ = 2 ^ (2 * Nat.log 2 D.q + 2) := by rw [← pow_mul]; congr 1; omega
    have hclog : D.labW ≤ 2 * Nat.log 2 D.q + 2 := by
      unfold FieldData.labW
      exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr hsq.le
    have hpow2 : Nat.log 2 D.q + 2 ≤ (Nat.log 2 D.q + 2) ^ 2 := by nlinarith
    omega

lemma cast_width_ui {P : FieldData → Prop} {X Y : FieldData → Type}
    [∀ D, Fintype (X D)] [∀ D, Fintype (Y D)]
    {w₁ w₂ : FieldData → ℕ} (hw : w₁ = w₂)
    {cin₁ : ∀ D, X D → Qubits (w₁ D)} {cout₁ : ∀ D, Y D → Qubits (w₁ D)}
    {cin₂ : ∀ D, X D → Qubits (w₂ D)} {cout₂ : ∀ D, Y D → Qubits (w₂ D)}
    {Φ : ∀ D, Matrix (Y D) (X D) ℂ}
    (hcin : ∀ D x i, cin₂ D x i = cin₁ D x ⟨i.val, hw ▸ i.isLt⟩)
    (hcout : ∀ D y i, cout₂ D y i = cout₁ D y ⟨i.val, hw ▸ i.isLt⟩)
    (h : UniformlyImplementsOn P cin₁ cout₁ Φ) :
    UniformlyImplementsOn P cin₂ cout₂ Φ := by
  subst hw
  have hcin' : cin₁ = cin₂ := by funext D x i; exact (hcin D x i).symm
  have hcout' : cout₁ = cout₂ := by funext D y i; exact (hcout D y i).symm
  subst hcin' hcout'
  exact h

lemma tagCode_xEmb_eq_wireEquiv (D : FieldData) (c : Option D.Lab) (i : Fin ((D.r + 1) * D.labW)) :
    D.tagCode (D.xEmb c) i =
      (appendCode (fun x => boolAppCode (zmodCode D.labW (D.q - 1)) (optEmb D x))
        (fun (_ : Unit) => fun (_ : Fin ((D.r + 1) * D.labW - (1 + D.labW))) => false) (c, ()))
        ⟨(wireEquiv D i).val, by
          have := (wireEquiv D i).isLt
          have hle := one_add_labW_le D
          omega⟩ := by
  have hle := one_add_labW_le D
  have hW := two_le_labW D
  have hR := D.hr
  let j : Fin ((1 + D.labW) + ((D.r + 1) * D.labW - (1 + D.labW))) :=
    ⟨(wireEquiv D i).val, by have := (wireEquiv D i).isLt; omega⟩
  have hj_eq : j.val = eNat D.labW i.val := rfl
  cases c with
  | none =>
      have hLHS : D.tagCode (D.xEmb none) i = false := by
        simp only [FieldData.xEmb, FieldData.tagCode, packNat]
        by_cases h0 : i.val / D.labW = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          change Nat.testBit (D.digit 0 (i.val / D.labW - 1)) (i.val % D.labW) = false
          have hd0 : D.digit 0 (i.val / D.labW - 1) = 0 := by simp [FieldData.digit]
          rw [hd0]; simp
      have hRHS : (appendCode (fun x => boolAppCode (zmodCode D.labW (D.q - 1)) (optEmb D x))
          (fun (_ : Unit) => fun (_ : Fin ((D.r + 1) * D.labW - (1 + D.labW))) => false) (none, ())) j = false := by
        dsimp only [appendCode]
        by_cases hjlt : j.val < 1 + D.labW
        · rw [show j = Fin.castAdd _ ⟨j.val, hjlt⟩ by ext; rfl, Fin.append_left]
          dsimp only [boolAppCode, optEmb]
          by_cases hj0 : j.val = 0
          · rw [show (⟨j.val, hjlt⟩ : Fin (1 + D.labW)) = Fin.castAdd _ ⟨0, by omega⟩ by ext; simp [hj0],
              Fin.append_left]
          · rw [show (⟨j.val, hjlt⟩ : Fin (1 + D.labW)) = Fin.natAdd 1 ⟨j.val - 1, by omega⟩ by ext; dsimp; omega,
              Fin.append_right]
            simp [zmodCode]
        · rw [show j = Fin.natAdd (1 + D.labW) ⟨j.val - (1 + D.labW), by omega⟩ by ext; dsimp; omega,
            Fin.append_right]
      rw [hLHS, hRHS]
  | some d =>
      have hdiv : i.val / D.labW < D.r + 1 := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using i.isLt)
      have hmod : i.val % D.labW < D.labW := Nat.mod_lt _ (by omega)
      by_cases hi0 : i.val = 0
      · have hL : D.tagCode (D.xEmb (some d)) i = true := by
          simp [FieldData.xEmb, FieldData.tagCode, packNat, hi0]
        have hR' : (appendCode (fun x => boolAppCode (zmodCode D.labW (D.q - 1)) (optEmb D x))
            (fun (_ : Unit) => fun (_ : Fin ((D.r + 1) * D.labW - (1 + D.labW))) => false) (some d, ())) j = true := by
          have hj0 : j.val = 0 := by simp [hj_eq, eNat, hi0]
          dsimp only [appendCode]
          rw [show j = Fin.castAdd _ ⟨0, by omega⟩ by ext; simp [hj0], Fin.append_left]
          dsimp only [boolAppCode, optEmb]
          rw [show (⟨0, by omega⟩ : Fin (1 + D.labW)) = Fin.castAdd _ ⟨0, by omega⟩ by ext; rfl,
            Fin.append_left]
        rw [hL, hR']
      · by_cases hi1 : i.val < D.labW
        · have hL : D.tagCode (D.xEmb (some d)) i = false := by
            simp only [FieldData.xEmb, FieldData.tagCode, packNat]
            have hd0 : i.val / D.labW = 0 := Nat.div_eq_of_lt hi1
            simp only [hd0, ↓reduceIte]
            have hm : i.val % D.labW = i.val := Nat.mod_eq_of_lt hi1
            rw [hm]
            cases hbit : i.val with
            | zero => exact absurd hbit hi0
            | succ k => simp [Nat.testBit_succ]
          have hR' : (appendCode (fun x => boolAppCode (zmodCode D.labW (D.q - 1)) (optEmb D x))
              (fun (_ : Unit) => fun (_ : Fin ((D.r + 1) * D.labW - (1 + D.labW))) => false) (some d, ())) j = false := by
            have hj_ge : 1 + D.labW ≤ j.val := by
              rw [hj_eq]; unfold eNat
              rw [if_neg hi0, if_pos hi1]; omega
            have hj_lt : j.val < (D.r + 1) * D.labW := (wireEquiv D i).isLt
            dsimp only [appendCode]
            rw [show j = Fin.natAdd (1 + D.labW) ⟨j.val - (1 + D.labW), by omega⟩ by ext; dsimp; omega,
              Fin.append_right]
          rw [hL, hR']
        · by_cases hi2 : i.val < 2 * D.labW
          · have hd1 : i.val / D.labW = 1 := by
              apply Nat.div_eq_of_lt_le <;> omega
            have hm1 : i.val % D.labW = i.val - D.labW := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have hL : D.tagCode (D.xEmb (some d)) i = Nat.testBit d.val (i.val - D.labW) := by
              simp only [FieldData.xEmb, FieldData.tagCode, packNat, hd1, hm1]
              simp
            have hj_in : 1 ≤ j.val ∧ j.val < 1 + D.labW := by
              rw [hj_eq]; unfold eNat
              rw [if_neg hi0, if_neg hi1, if_pos hi2]; omega
            have hj_sub : j.val - 1 = i.val - D.labW := by
              rw [hj_eq]; unfold eNat
              rw [if_neg hi0, if_neg hi1, if_pos hi2]; omega
            have hR' : (appendCode (fun x => boolAppCode (zmodCode D.labW (D.q - 1)) (optEmb D x))
                (fun (_ : Unit) => fun (_ : Fin ((D.r + 1) * D.labW - (1 + D.labW))) => false) (some d, ())) j =
                Nat.testBit d.val (i.val - D.labW) := by
              dsimp only [appendCode]
              rw [show j = Fin.castAdd _ ⟨j.val, hj_in.2⟩ by ext; rfl, Fin.append_left]
              dsimp only [boolAppCode, optEmb]
              rw [show (⟨j.val, hj_in.2⟩ : Fin (1 + D.labW)) = Fin.natAdd 1 ⟨j.val - 1, by omega⟩ by ext; dsimp; omega,
                Fin.append_right]
              simp [zmodCode, hj_sub]
            rw [hL, hR']
          · have h2le : 2 ≤ i.val / D.labW :=
              (Nat.le_div_iff_mul_le (by have := two_le_labW D; omega)).mpr (by omega)
            have hd2 : i.val / D.labW ≠ 0 ∧ i.val / D.labW ≠ 1 := by omega
            have hL : D.tagCode (D.xEmb (some d)) i = false := by
              simp only [FieldData.xEmb, FieldData.tagCode, packNat, hd2.1, hd2.2, ↓reduceIte,
                Nat.zero_testBit]
            have hj_ge : 1 + D.labW ≤ j.val := by
              rw [hj_eq]; unfold eNat
              rw [if_neg hi0, if_neg hi1, if_neg hi2]; omega
            have hj_lt : j.val < (D.r + 1) * D.labW := (wireEquiv D i).isLt
            have hR' : (appendCode (fun x => boolAppCode (zmodCode D.labW (D.q - 1)) (optEmb D x))
                (fun (_ : Unit) => fun (_ : Fin ((D.r + 1) * D.labW - (1 + D.labW))) => false) (some d, ())) j = false := by
              dsimp only [appendCode]
              rw [show j = Fin.natAdd (1 + D.labW) ⟨j.val - (1 + D.labW), by omega⟩ by ext; dsimp; omega,
                Fin.append_right]
            rw [hL, hR']

end GL2QFT_Fmult_Aux

theorem solution :
    UniformlyImplementsOn (fun _ => True)
      (fun D c => D.tagCode (D.xEmb c))
      (fun D c => D.tagCode (D.xEmb c))
      (fun D => phiFmult D) := by
  have h1 := GL2QFT.Circuits.uniformlyImplementsOn_controlled GL2QFT_Fmult_Aux.qftModN_qSubOne
  have h2 := GL2QFT.Circuits.uniformlyImplementsOn_restrict
    GL2QFT_Fmult_Aux.optEmb GL2QFT_Fmult_Aux.optEmb h1
    (fun D _ => GL2QFT_Fmult_Aux.optEmb_injective D)
    (fun D _ => GL2QFT_Fmult_Aux.optEmb_injective D)
    (fun D _ x' y hy => by
      rcases y with ⟨b, a⟩
      cases b
      · have ha0 : a ≠ 0 := fun h => hy none (by subst h; rfl)
        cases x' with
        | none => simp [GL2QFT_Fmult_Aux.optEmb, ctrlMat, ha0]
        | some d => simp [GL2QFT_Fmult_Aux.optEmb, ctrlMat]
      · exact absurd rfl (hy (some a)))
  have h3 := GL2QFT.Circuits.uniformlyImplementsOn_eq h2
    (fun D _ => by convert GL2QFT_Fmult_Aux.ctrlMat_qft_submatrix_eq_phiFmult D)
  have h4 := GL2QFT.Circuits.uniformlyImplementsOn_frame_right
    (B := fun _ => Unit)
    (fun D (_ : Unit) => fun (_ : Fin ((D.r + 1) * D.labW - (1 + D.labW))) => false)
    h3
    (fun _ _ a b _ => Subsingleton.elim a b)
    (by
      obtain ⟨fw, hfw, hfeq⟩ := GL2QFT_Fmult_Aux.hw_one_add_labW_poly
      exact ⟨fw, hfw, fun D _ => hfeq D⟩)
    (by
      obtain ⟨fb, hfb, hfeq⟩ := GL2QFT_Fmult_Aux.hbw_pad_poly
      exact ⟨fb, hfb, fun D _ => hfeq D⟩)
  have h5 := GL2QFT.Circuits.uniformlyImplementsOn_restrict
    (fun _ c => (c, ())) (fun _ c => (c, ())) h4
    (fun _ _ _ _ h => (Prod.ext_iff.mp h).1)
    (fun _ _ _ _ h => (Prod.ext_iff.mp h).1)
    (fun _ _ _ y hy => absurd (Prod.ext rfl (Subsingleton.elim _ _)) (hy y.1))
  have h5' := GL2QFT.Circuits.uniformlyImplementsOn_eq (Φ' := fun D => phiFmult D) h5 (fun D _ => by
    ext a b; simp [frameMatRight])
  have hw_eq : (fun D : FieldData => (1 + D.labW) + ((D.r + 1) * D.labW - (1 + D.labW))) =
      (fun D : FieldData => (D.r + 1) * D.labW) := by
    funext D; have := GL2QFT_Fmult_Aux.one_add_labW_le D; omega
  have h6 := GL2QFT_Fmult_Aux.cast_width_ui hw_eq
    (cin₂ := fun D c i =>
      (appendCode (fun x => boolAppCode (zmodCode D.labW (D.q - 1)) (GL2QFT_Fmult_Aux.optEmb D x))
        (fun (_ : Unit) => fun (_ : Fin ((D.r + 1) * D.labW - (1 + D.labW))) => false) (c, ()))
        ⟨i.val, by have := i.isLt; have := GL2QFT_Fmult_Aux.one_add_labW_le D; omega⟩)
    (cout₂ := fun D c i =>
      (appendCode (fun x => boolAppCode (zmodCode D.labW (D.q - 1)) (GL2QFT_Fmult_Aux.optEmb D x))
        (fun (_ : Unit) => fun (_ : Fin ((D.r + 1) * D.labW - (1 + D.labW))) => false) (c, ()))
        ⟨i.val, by have := i.isLt; have := GL2QFT_Fmult_Aux.one_add_labW_le D; omega⟩)
    (fun D c i => rfl) (fun D c i => rfl) h5'
  have h7 := GL2QFT_Fmult_Aux.concrete_wireEquiv_ui h6
  have hcode : (fun D c i =>
      (appendCode (fun x => boolAppCode (zmodCode D.labW (D.q - 1)) (GL2QFT_Fmult_Aux.optEmb D x))
        (fun (_ : Unit) => fun (_ : Fin ((D.r + 1) * D.labW - (1 + D.labW))) => false) (c, ()))
        ⟨(GL2QFT_Fmult_Aux.wireEquiv D i).val, by
          have := (GL2QFT_Fmult_Aux.wireEquiv D i).isLt
          have := GL2QFT_Fmult_Aux.one_add_labW_le D; omega⟩) =
      (fun D c => D.tagCode (D.xEmb c)) := by
    funext D c i
    exact (GL2QFT_Fmult_Aux.tagCode_xEmb_eq_wireEquiv D c i).symm
  rw [hcode] at h7
  exact h7
