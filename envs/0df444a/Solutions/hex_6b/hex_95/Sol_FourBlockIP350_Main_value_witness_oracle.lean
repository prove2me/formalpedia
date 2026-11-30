-- Prove2me | solution 1 for FourBlockIP350.Main.value_witness_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:41:28.878135+00:00
-- url     : https://prove2.me/submissions/bba6441e-bafd-4f89-aaf9-8cb001a89c6e

import Mathlib
import Definitions.hex_43.hex_2f.Def_FourBlockIP350_VW_Spec
import Definitions.hex_cd.hex_9b.Def_FourBlockIP350_NF_PParse
import Definitions.hex_28.hex_83.Def_FourBlockIP350_NF_PPoly
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_3f.hex_da.Thm_FourBlockIP350_NF_bestStep_exists
import Theorems.hex_c1.hex_a8.Thm_FourBlockIP350_NF_solve_correct
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
import Theorems.hex_0a.hex_15.Thm_FourBlockIP350_Main_Bridge_computablePair_of_poly
import Theorems.hex_f7.hex_ce.Thm_FourBlockIP350_Main_Bridge_intmul_fpt_of_poly
namespace FourBlockIP350.VW.A
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic FourBlockIP350.Main
open FourBlockIP350.NF
def rdE (r : List Bool) : ℤ × List Bool :=
  if r.head?.getD false then PARSE.rdI r.tail else ((0 : ℤ), r.tail)
theorem rdE_poly : Poly rdE := by
  unfold rdE
  exact Poly.ite (Poly.list_head false) (Poly.comp PARSE.rdI_poly Poly.list_tail)
    (Poly.pair (Automatic.Poly.const _) Poly.list_tail)
theorem rdE_enc (e : Option ℤ) (r : List Bool) : rdE (encEndpoint e ++ r) = (e.getD 0, r) := by
  cases e with
  | none => simp [rdE, encEndpoint]
  | some a =>
    simp only [rdE, encEndpoint, List.cons_append, List.head?_cons, Option.getD_some, if_true,
      List.tail_cons]
    exact PARSE.rdI_enc a r
theorem rdE_len (r : List Bool) :
    (rdE r).2.length + 2 * (rdE r).1.natAbs.size ≤ r.length := by
  unfold rdE
  split
  · have := PARSE.rdI_len r.tail
    simp only [List.length_tail] at this
    omega
  · simp
def stepE (st : List Bool × List ℤ) : List Bool × List ℤ :=
  ((rdE st.1).2, st.2 ++ [(rdE st.1).1])
theorem stepE_poly : Poly stepE := by
  unfold stepE
  have h1 : Poly (fun st : List Bool × List ℤ => rdE st.1) := Poly.comp rdE_poly Poly.fst
  have h2 : Poly (fun st : List Bool × List ℤ => [(rdE st.1).1]) :=
    Poly.comp (f := fun x : ℤ × List ℤ => x.1 :: x.2) Poly.list_cons
      (Poly.pair (Poly.comp (f := fun y : ℤ × List Bool => y.1) Poly.fst h1) (Automatic.Poly.const []))
  exact Poly.pair (Poly.comp (f := fun y : ℤ × List Bool => y.2) Poly.snd h1)
    (Poly.comp (f := fun x : List ℤ × List ℤ => x.1 ++ x.2) Poly.list_append
      (Poly.pair Poly.snd h2))
theorem stepE_grow (st : List Bool × List ℤ) : (enc (stepE st)).length ≤ (enc st).length + 7 := by
  show (encodePair enc enc (stepE st)).length ≤ (encodePair enc enc st).length + 7
  rw [encodePair_length, encodePair_length]
  unfold stepE
  simp only
  rw [PARSE.encBools_length, PARSE.encBools_length, PARSE.encInts_append_length]
  have := rdE_len st.1
  omega
def rdLE (x : List Bool × List Bool) : List ℤ × List Bool :=
  let st := ((List.range x.1.length).filter (fun i => decide (i < (PARSE.rd x.2).1))).foldl
    (fun st _ => stepE st) ((PARSE.rd x.2).2, ([] : List ℤ))
  (st.2, st.1)
theorem rdLE_fold_poly : Poly (fun x : List Bool × List Bool =>
    ((List.range x.1.length).filter (fun i => decide (i < (PARSE.rd x.2).1))).foldl
      (fun st _ => stepE st) ((PARSE.rd x.2).2, ([] : List ℤ))) := by
  apply FptBridge.poly_foldl_grow
    (op := fun (_ : List Bool × List Bool) (st : List Bool × List ℤ) (_ : ℕ) => stepE st)
    (xs := fun x => (List.range x.1.length).filter (fun i => decide (i < (PARSE.rd x.2).1)))
    (g0 := fun x => ((PARSE.rd x.2).2, ([] : List ℤ)))
  · exact Poly.comp stepE_poly (Poly.comp Poly.fst Poly.snd)
  · apply Poly.list_filter (f := fun (x : List Bool × List Bool) (i : ℕ) => decide (i < (PARSE.rd x.2).1))
      (as := fun x : List Bool × List Bool => List.range x.1.length)
    · have : Poly (fun x : (List Bool × List Bool) × ℕ => (PARSE.rd x.1.2).1) :=
        Poly.comp (f := fun y : ℕ × List Bool => y.1) Poly.fst
          (Poly.comp PARSE.rd_poly (Poly.comp Poly.snd Poly.fst))
      exact Poly.nat_lt_comp Poly.snd this
    · exact Poly.comp (f := fun xs : List Bool => List.range xs.length) Poly.list_indices Poly.fst
  · exact Poly.pair (Poly.comp (f := fun y : ℕ × List Bool => y.2) Poly.snd
      (Poly.comp PARSE.rd_poly Poly.snd)) (Automatic.Poly.const _)
  · intro a g b
    show (enc (stepE g)).length ≤ (enc g).length + 0 * _ + (Polynomial.C 7).eval (enc a).length
    rw [Polynomial.eval_C, zero_mul, add_zero]
    exact stepE_grow g
theorem rdLE_poly : Poly rdLE := by
  unfold rdLE
  exact Poly.pair (Poly.comp Poly.snd rdLE_fold_poly) (Poly.comp Poly.fst rdLE_fold_poly)
theorem fold_stepE : ∀ (ys : List (Option ℤ)) (l : List ℕ) (rest : List Bool) (acc : List ℤ),
    l.length = ys.length →
    l.foldl (fun st _ => stepE st) (ys.flatMap encEndpoint ++ rest, acc) =
      (rest, acc ++ ys.map (fun e => e.getD 0))
  | [], [], rest, acc, _ => by simp
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: ys, _ :: l, rest, acc, h => by
    rw [List.foldl_cons]
    have hs : stepE ((y :: ys).flatMap encEndpoint ++ rest, acc) =
        (ys.flatMap encEndpoint ++ rest, acc ++ [y.getD 0]) := by
      unfold stepE
      rw [List.flatMap_cons, List.append_assoc, rdE_enc]
    rw [hs, fold_stepE ys l rest (acc ++ [y.getD 0]) (by simpa using h)]
    simp
theorem rdLE_enc (w : List Bool) (xs : List (Option ℤ)) (rest : List Bool)
    (h : xs.length ≤ w.length) :
    rdLE (w, encList encEndpoint xs ++ rest) = (xs.map (fun e => e.getD 0), rest) := by
  unfold rdLE encList
  simp only
  rw [List.append_assoc, PARSE.rd_encNat, PARSE.filter_range_lt h, fold_stepE xs _ rest [] (by simp)]
  simp
theorem le_flatMap_encEndpoint (xs : List (Option ℤ)) :
    xs.length ≤ (xs.flatMap encEndpoint).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : 1 ≤ (encEndpoint x).length := by cases x <;> simp [encEndpoint]
    omega
theorem le_encListE (xs : List (Option ℤ)) : xs.length ≤ (encList encEndpoint xs).length := by
  unfold encList; simp only [List.length_append]; have := le_flatMap_encEndpoint xs; omega
def t4 (w : List Bool) : List Bool := (rdLE (w, PARSE.s3 w)).2
def t5 (w : List Bool) : List Bool := (rdLE (w, t4 w)).2
theorem rdLEw_poly {s : List Bool → List Bool} (hs : Poly s) :
    Poly (fun w => rdLE (w, s w)) := Poly.comp rdLE_poly (Poly.pair Poly.identity hs)
theorem rdLEw1_poly {s : List Bool → List Bool} (hs : Poly s) :
    Poly (fun w => (rdLE (w, s w)).1) :=
  Poly.comp (f := fun y : List ℤ × List Bool => y.1) Poly.fst (rdLEw_poly hs)
theorem rdLEw2_poly {s : List Bool → List Bool} (hs : Poly s) :
    Poly (fun w => (rdLE (w, s w)).2) :=
  Poly.comp (f := fun y : List ℤ × List Bool => y.2) Poly.snd (rdLEw_poly hs)
theorem t4_poly : Poly t4 := rdLEw2_poly PARSE.s3_poly
theorem t5_poly : Poly t5 := rdLEw2_poly t4_poly
def pfb (w : List Bool) : FBData :=
  ((PARSE.rd w).1, (PARSE.rd (PARSE.rd w).2).1, (PARSE.rdL (w, PARSE.s0 w)).1,
    (PARSE.rdL (w, PARSE.s1 w)).1, (PARSE.rdL (w, PARSE.s2 w)).1,
    (rdLE (w, PARSE.s3 w)).1, (rdLE (w, t4 w)).1, (PARSE.rdL (w, t5 w)).1)
theorem pfb_poly : Poly pfb := by
  unfold pfb
  exact Poly.pair PARSE.rd1_poly (Poly.pair (Poly.comp (f := fun w : List Bool => (PARSE.rd w).1)
    (g := fun w : List Bool => (PARSE.rd w).2) PARSE.rd1_poly PARSE.rd2_poly)
    (Poly.pair (PARSE.rdLw1_poly PARSE.s0_poly) (Poly.pair (PARSE.rdLw1_poly PARSE.s1_poly)
      (Poly.pair (PARSE.rdLw1_poly PARSE.s2_poly) (Poly.pair (rdLEw1_poly PARSE.s3_poly)
        (Poly.pair (rdLEw1_poly t4_poly) (PARSE.rdLw1_poly t5_poly)))))))
theorem pfb_enc {k n : ℕ} (I : FourBlock k n) (x : ZVec k) :
    pfb (encFourBlock I ++ encVector (List.finRange k) x) = fbData I x := by
  set w := encFourBlock I ++ encVector (List.finRange k) x with hw
  set E1 := encList encInt ((blockOrder k n).flatMap fun r =>
    (blockOrder k n).map fun j => I.program.matrix r j) with hE1
  set E2 := encList encInt ((blockOrder k n).map I.b) with hE2
  set E3 := encList encInt ((blockOrder k n).map I.c) with hE3
  set E4 := encList encEndpoint ((blockOrder k n).map I.lower) with hE4
  set E5 := encList encEndpoint ((blockOrder k n).map I.upper) with hE5
  set E6 := encList encInt ((List.finRange k).map x) with hE6
  have hw' : w = encNat k ++ (encNat n ++ (E1 ++ (E2 ++ (E3 ++ (E4 ++ (E5 ++ E6)))))) := by
    rw [hw, hE1, hE2, hE3, hE4, hE5, hE6]; unfold encFourBlock encVector; simp only [List.append_assoc]
  have hlen : E1.length + E2.length + E3.length + E4.length + E5.length + E6.length ≤ w.length := by
    rw [hw']; simp only [List.length_append]; omega
  have l1 := PARSE.le_encList ((blockOrder k n).flatMap fun r =>
    (blockOrder k n).map fun j => I.program.matrix r j)
  have l2 := PARSE.le_encList ((blockOrder k n).map I.b)
  have l3 := PARSE.le_encList ((blockOrder k n).map I.c)
  have l4 := le_encListE ((blockOrder k n).map I.lower)
  have l5 := le_encListE ((blockOrder k n).map I.upper)
  have l6 := PARSE.le_encList ((List.finRange k).map x)
  rw [← hE1] at l1; rw [← hE2] at l2; rw [← hE3] at l3; rw [← hE4] at l4; rw [← hE5] at l5
  rw [← hE6] at l6
  have r1 : PARSE.rd w = (k, encNat n ++ (E1 ++ (E2 ++ (E3 ++ (E4 ++ (E5 ++ E6)))))) := by
    rw [hw', PARSE.rd_encNat]
  have r2 : PARSE.rd (encNat n ++ (E1 ++ (E2 ++ (E3 ++ (E4 ++ (E5 ++ E6)))))) =
      (n, E1 ++ (E2 ++ (E3 ++ (E4 ++ (E5 ++ E6))))) := PARSE.rd_encNat _ _
  have h0 : PARSE.s0 w = E1 ++ (E2 ++ (E3 ++ (E4 ++ (E5 ++ E6)))) := by
    unfold PARSE.s0; rw [r1, r2]
  have q1 : PARSE.rdL (w, PARSE.s0 w) = ((blockOrder k n).flatMap fun r =>
      (blockOrder k n).map fun j => I.program.matrix r j, E2 ++ (E3 ++ (E4 ++ (E5 ++ E6)))) := by
    rw [h0]; exact PARSE.rdL_enc _ _ _ (by omega)
  have h1 : PARSE.s1 w = E2 ++ (E3 ++ (E4 ++ (E5 ++ E6))) := by unfold PARSE.s1; rw [q1]
  have q2 : PARSE.rdL (w, PARSE.s1 w) = ((blockOrder k n).map I.b, E3 ++ (E4 ++ (E5 ++ E6))) := by
    rw [h1]; exact PARSE.rdL_enc _ _ _ (by omega)
  have h2 : PARSE.s2 w = E3 ++ (E4 ++ (E5 ++ E6)) := by unfold PARSE.s2; rw [q2]
  have q3 : PARSE.rdL (w, PARSE.s2 w) = ((blockOrder k n).map I.c, E4 ++ (E5 ++ E6)) := by
    rw [h2]; exact PARSE.rdL_enc _ _ _ (by omega)
  have h3 : PARSE.s3 w = E4 ++ (E5 ++ E6) := by unfold PARSE.s3; rw [q3]
  have q4 : rdLE (w, PARSE.s3 w) =
      (((blockOrder k n).map I.lower).map (fun e => e.getD 0), E5 ++ E6) := by
    rw [h3]; exact rdLE_enc _ _ _ (by omega)
  have h4 : t4 w = E5 ++ E6 := by unfold t4; rw [q4]
  have q5 : rdLE (w, t4 w) = (((blockOrder k n).map I.upper).map (fun e => e.getD 0), E6) := by
    rw [h4]; exact rdLE_enc _ _ _ (by omega)
  have h5 : t5 w = E6 := by unfold t5; rw [q5]
  have q6 : PARSE.rdL (w, t5 w) = ((List.finRange k).map x, []) := by
    rw [h5, ← List.append_nil E6]; exact PARSE.rdL_enc _ _ _ (by omega)
  unfold pfb
  rw [r1, r2, q1, q2, q3, q4, q5, q6]
  simp only [List.map_map]
  rfl
abbrev E := Bool × FBData
def rgx (e : ℕ) (l : List ℤ) : List ℕ := PARSE.rg e l
def ent (p : (E × ℕ) × ℕ) (b : ℕ) : ℤ :=
  Mget p.1.1.2 (if p.1.1.1 then kc p.1.1.2 + p.1.2 * kc p.1.1.2 + p.2 else p.2)
    (kc p.1.1.2 + p.1.2 * kc p.1.1.2 + b)
def rowE (p : (E × ℕ) × ℕ) : List ℤ := (PARSE.rg (kc p.1.1.2) p.1.1.2.2.2.2.2.2.2.2).map (ent p)
def blkE (p : E × ℕ) : List (List ℤ) :=
  (PARSE.rg (kc p.1.2) p.1.2.2.2.2.2.2.2.2).map (fun a => rowE (p, a))
def matsE (e : E) : List (List (List ℤ)) :=
  (PARSE.rg (ncap e.2) e.2.2.2.2.1).map (fun i => blkE (e, i))
def lInst (d : FBData) : Inst := (0, 0, matsE (false, d), matsE (true, d), [], [], [], [])
theorem pM_poly : Poly (fun d : FBData => d.2.2.1) := Poly.comp Poly.fst (Poly.comp Poly.snd Poly.snd)
theorem pb_poly : Poly (fun d : FBData => d.2.2.2.1) :=
  Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.snd))
theorem px_poly : Poly (fun d : FBData => d.2.2.2.2.2.2.2) :=
  Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd
    (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.snd)))))
theorem kc_poly : Poly kc := by
  unfold kc
  exact Poly.comp PARSE.min_poly (Poly.pair Poly.fst (Poly.comp Poly.list_length px_poly))
theorem ncap_poly : Poly ncap := by
  unfold ncap
  exact Poly.comp PARSE.min_poly (Poly.pair (Poly.comp Poly.fst Poly.snd)
    (Poly.comp Poly.list_length pb_poly))
theorem dimN_poly : Poly dimN := by
  unfold dimN
  exact PARSE.padd kc_poly (PARSE.pmul ncap_poly kc_poly)
theorem Mget_poly : Poly (fun p : FBData × ℕ × ℕ => Mget p.1 p.2.1 p.2.2) := by
  have : (fun p : FBData × ℕ × ℕ => Mget p.1 p.2.1 p.2.2) =
      fun p => (p.1.2.2.1)[p.2.1 * dimN p.1 + p.2.2]?.getD 0 := by
    funext p; unfold Mget; rw [List.getD_eq_getElem?_getD]
  rw [this]
  exact Poly.list_getD_comp 0 (Poly.comp (f := fun d : FBData => d.2.2.1)
      (g := fun p : FBData × ℕ × ℕ => p.1) pM_poly Poly.fst)
    (PARSE.padd (PARSE.pmul (Poly.comp Poly.fst Poly.snd) (Poly.comp dimN_poly Poly.fst))
      (Poly.comp Poly.snd Poly.snd))
theorem ent_poly : Poly (fun x : ((E × ℕ) × ℕ) × ℕ => ent x.1 x.2) := by
  unfold ent
  have hE : Poly (fun x : ((E × ℕ) × ℕ) × ℕ => x.1.1.1) :=
    Poly.comp Poly.fst (Poly.comp Poly.fst Poly.fst)
  have hf : Poly (fun x : ((E × ℕ) × ℕ) × ℕ => x.1.1.1.1) := Poly.comp Poly.fst hE
  have hd : Poly (fun x : ((E × ℕ) × ℕ) × ℕ => x.1.1.1.2) := Poly.comp Poly.snd hE
  have hK : Poly (fun x : ((E × ℕ) × ℕ) × ℕ => kc x.1.1.1.2) := Poly.comp kc_poly hd
  have hi : Poly (fun x : ((E × ℕ) × ℕ) × ℕ => x.1.1.2) :=
    Poly.comp Poly.snd (Poly.comp Poly.fst Poly.fst)
  have hr : Poly (fun x : ((E × ℕ) × ℕ) × ℕ => x.1.2) := Poly.comp Poly.snd Poly.fst
  have hc : Poly (fun x : ((E × ℕ) × ℕ) × ℕ => x.2) := Poly.snd
  have hrow : Poly (fun x : ((E × ℕ) × ℕ) × ℕ =>
      if x.1.1.1.1 then kc x.1.1.1.2 + x.1.1.2 * kc x.1.1.1.2 + x.1.2 else x.1.2) :=
    Poly.ite hf (PARSE.padd (PARSE.padd hK (PARSE.pmul hi hK)) hr) hr
  exact Poly.comp Mget_poly (Poly.pair hd (Poly.pair hrow
    (PARSE.padd (PARSE.padd hK (PARSE.pmul hi hK)) hc)))
theorem rowE_poly : Poly rowE := by
  unfold rowE
  apply Poly.list_map (f := fun (p : (E × ℕ) × ℕ) (c : ℕ) => ent p c)
    (as := fun p : (E × ℕ) × ℕ => PARSE.rg (kc p.1.1.2) p.1.1.2.2.2.2.2.2.2.2)
  · exact ent_poly
  · have hd : Poly (fun p : (E × ℕ) × ℕ => p.1.1.2) :=
      Poly.comp Poly.snd (Poly.comp Poly.fst Poly.fst)
    exact Poly.comp PARSE.rg_poly (Poly.pair (Poly.comp kc_poly hd) (Poly.comp px_poly hd))
theorem blkE_poly : Poly blkE := by
  unfold blkE
  apply Poly.list_map (f := fun (p : E × ℕ) (r : ℕ) => rowE (p, r))
    (as := fun p : E × ℕ => PARSE.rg (kc p.1.2) p.1.2.2.2.2.2.2.2.2)
  · exact rowE_poly
  · have hd : Poly (fun p : E × ℕ => p.1.2) := Poly.comp Poly.snd Poly.fst
    exact Poly.comp PARSE.rg_poly (Poly.pair (Poly.comp kc_poly hd) (Poly.comp px_poly hd))
theorem matsE_poly : Poly matsE := by
  unfold matsE
  apply Poly.list_map (f := fun (e : E) (i : ℕ) => blkE (e, i))
    (as := fun e : E => PARSE.rg (ncap e.2) e.2.2.2.2.1)
  · exact blkE_poly
  · have hd : Poly (fun e : E => e.2) := Poly.snd
    exact Poly.comp PARSE.rg_poly (Poly.pair (Poly.comp ncap_poly hd) (Poly.comp pb_poly hd))
theorem lInst_poly : Poly lInst := by
  unfold lInst
  have hm : ∀ b : Bool, Poly (fun d : FBData => matsE (b, d)) := fun b =>
    Poly.comp matsE_poly (Poly.pair (Automatic.Poly.const b) Poly.identity)
  exact Poly.pair (Automatic.Poly.const _) (Poly.pair (Automatic.Poly.const _)
    (Poly.pair (hm false) (Poly.pair (hm true) (Automatic.Poly.const _))))
section fb
variable {k n : ℕ} (I : FourBlock k n) (x : ZVec k)
theorem kc_fb : kc (fbData I x) = k := by
  unfold kc fbData; simp
theorem ncap_fb (hk : 0 < k) : ncap (fbData I x) = n := by
  unfold ncap fbData
  simp only [List.length_map, PARSE.blockOrder_length]
  apply min_eq_left
  have : n ≤ n * k := Nat.le_mul_of_pos_right n hk
  omega
theorem dimN_fb (hk : 0 < k) : dimN (fbData I x) = k + n * k := by
  unfold dimN; rw [kc_fb, ncap_fb I x hk]
theorem M_get (hk : 0 < k) (r c : ℕ) (hc : c < k + n * k) :
    Mget (fbData I x) r c =
      ((blockOrder k n)[r]?.bind fun row =>
        ((blockOrder k n).map fun j => I.program.matrix row j)[c]?).getD 0 := by
  unfold Mget
  rw [dimN_fb I x hk, List.getD_eq_getElem?_getD]
  show (((blockOrder k n).flatMap fun r =>
      (blockOrder k n).map fun j => I.program.matrix r j)[r * (k + n * k) + c]?).getD 0 = _
  rw [PARSE.flatMap_getElem? _ (k + n * k) (by intro a; simp [PARSE.blockOrder_length]) hc]
theorem M_B (hk : 0 < k) (i a b : ℕ) (hi : i < n) (ha : a < k) (hb : b < k) :
    Mget (fbData I x) a (k + i * k + b) = I.localPart.B ⟨i, hi⟩ ⟨a, ha⟩ ⟨b, hb⟩ := by
  have hc : k + i * k + b < k + n * k := by nlinarith
  rw [M_get I x hk a _ hc, PARSE.blockOrder_get_none k n a ha]
  simp only [Option.bind_some, List.getElem?_map, PARSE.blockOrder_get_some k n i b hi hb,
    Option.map_some, Option.getD_some]
  simp [FourBlock.program, NFold.matrix]
theorem M_D (hk : 0 < k) (i a b : ℕ) (hi : i < n) (ha : a < k) (hb : b < k) :
    Mget (fbData I x) (k + i * k + a) (k + i * k + b) = I.localPart.D ⟨i, hi⟩ ⟨a, ha⟩ ⟨b, hb⟩ := by
  have hc : k + i * k + b < k + n * k := by nlinarith
  rw [M_get I x hk _ _ hc, PARSE.blockOrder_get_some k n i a hi ha]
  simp only [Option.bind_some, List.getElem?_map, PARSE.blockOrder_get_some k n i b hi hb,
    Option.map_some, Option.getD_some]
  simp [FourBlock.program, NFold.matrix]
theorem x_len : (fbData I x).2.2.2.2.2.2.2.length = k := by simp [fbData]
theorem b_len : (fbData I x).2.2.2.1.length = k + n * k := by
  simp [fbData, PARSE.blockOrder_length]
theorem matsE_B (hk : 0 < k) :
    matsE (false, fbData I x) = (List.finRange n).map (fun i => matL (I.localPart.B i)) := by
  have hn : n ≤ (fbData I x).2.2.2.1.length := by
    rw [b_len]; have : n ≤ n * k := Nat.le_mul_of_pos_right n hk
    omega
  have hkx : k ≤ (fbData I x).2.2.2.2.2.2.2.length := by rw [x_len]
  unfold matsE
  simp only [PARSE.rg, ncap_fb I x hk, PARSE.filter_range_lt hn]
  apply PARSE.range_map_finRange
  intro i
  unfold blkE matL
  simp only [PARSE.rg, kc_fb, PARSE.filter_range_lt hkx]
  apply PARSE.range_map_finRange
  intro a
  unfold rowE
  simp only [PARSE.rg, kc_fb, PARSE.filter_range_lt hkx]
  apply PARSE.range_map_finRange
  intro b
  unfold ent
  simp only [kc_fb, Bool.false_eq_true, if_false]
  exact M_B I x hk i a b i.2 a.2 b.2
theorem matsE_D (hk : 0 < k) :
    matsE (true, fbData I x) = (List.finRange n).map (fun i => matL (I.localPart.D i)) := by
  have hn : n ≤ (fbData I x).2.2.2.1.length := by
    rw [b_len]; have : n ≤ n * k := Nat.le_mul_of_pos_right n hk
    omega
  have hkx : k ≤ (fbData I x).2.2.2.2.2.2.2.length := by rw [x_len]
  unfold matsE
  simp only [PARSE.rg, ncap_fb I x hk, PARSE.filter_range_lt hn]
  apply PARSE.range_map_finRange
  intro i
  unfold blkE matL
  simp only [PARSE.rg, kc_fb, PARSE.filter_range_lt hkx]
  apply PARSE.range_map_finRange
  intro a
  unfold rowE
  simp only [PARSE.rg, kc_fb, PARSE.filter_range_lt hkx]
  apply PARSE.range_map_finRange
  intro b
  unfold ent
  simp only [kc_fb, if_true]
  exact M_D I x hk i a b i.2 a.2 b.2
theorem maxEntry_fb (hk : 0 < k) :
    maxEntryL (lInst (fbData I x)) = maxEntry I.localPart := by
  let Q : BoundedNFold k n := ⟨I.localPart, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
  have h := PARSE.maxEntryL_inst Q
  have e : maxEntryL (lInst (fbData I x)) = maxEntryL (instData Q) := by
    unfold maxEntryL lInst instData Inst.Bs Inst.Ds
    simp only
    rw [matsE_B I x hk, matsE_D I x hk]
  rw [e, h]
end fb
def w3 (w : List Bool) : List Bool := w ++ w ++ w
theorem w3_poly : Poly w3 := by
  unfold w3
  have h1 : Poly (fun w : List Bool => w ++ w) :=
    Poly.comp (f := fun x : List Bool × List Bool => x.1 ++ x.2) Poly.list_append
      (Poly.pair Poly.identity Poly.identity)
  exact Poly.comp (f := fun x : List Bool × List Bool => x.1 ++ x.2) Poly.list_append
    (Poly.pair h1 Poly.identity)
theorem max1_poly {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => max (f a) 1) := by
  have : (fun a => max (f a) 1) = fun a => f a + (1 - f a) := by
    funext a; rcases Nat.eq_zero_or_pos (f a) with h | h
    · rw [h]; rfl
    · rw [max_eq_left h, show 1 - f a = 0 by omega]; rfl
  rw [this]
  exact PARSE.padd hf (Poly.comp (f := fun x : ℕ × ℕ => x.1 - x.2) (g := fun a => (1, f a))
    Poly.nat_sub (Poly.pair (Automatic.Poly.const 1) hf))
def kfw (w : List Bool) : ℕ :=
  PARSE.kapL ((3 * min (pfb w).1 w.length, max (maxEntryL (lInst (pfb w))) 1), PARSE.units (w3 w))
theorem kfw_poly : Poly kfw := by
  unfold kfw
  have h1 : Poly (fun w : List Bool => (pfb w).1) :=
    Poly.comp (f := fun d : FBData => d.1) Poly.fst pfb_poly
  have h2 : Poly (fun w : List Bool => 3 * min (pfb w).1 w.length) :=
    PARSE.pmul (Automatic.Poly.const 3) (Poly.comp PARSE.min_poly (Poly.pair h1 Poly.list_length))
  have h3 : Poly (fun w : List Bool => maxEntryL (lInst (pfb w))) :=
    Poly.comp PARSE.maxEntryL_poly (Poly.comp lInst_poly pfb_poly)
  exact Poly.comp PARSE.kapL_poly (Poly.pair (Poly.pair h2 (max1_poly h3))
    (Poly.comp PARSE.units_poly w3_poly))
theorem kfw_enc {k n : ℕ} (I : FourBlock k n) (x : ZVec k) (hk : 0 < k) :
    kfw (encFourBlock I ++ encVector (List.finRange k) x) =
      kap (3 * k) (max (maxEntry I.localPart) 1) := by
  set w := encFourBlock I ++ encVector (List.finRange k) x with hw
  have hkw : k ≤ w.length := by
    have := PARSE.le_encList ((List.finRange k).map x)
    rw [hw, List.length_append]
    unfold encVector
    simp only [List.length_map, List.length_finRange] at this
    omega
  unfold kfw
  rw [hw, pfb_enc, maxEntry_fb I x hk, ← hw]
  show PARSE.kapL ((3 * min k w.length, _), _) = _
  rw [min_eq_left hkw]
  apply PARSE.kapL_eq
  simp [PARSE.units, w3]; omega
def e1 (K Dl : ℕ) : ℕ := K * (2 * K * Dl + 2)
def eG (K Dl : ℕ) : ℕ := K * (2 * K * K * Dl + 2 + e1 K Dl) + e1 K Dl
def EE (K Dl : ℕ) : ℕ := (K + 2) * (2 * Dl + 4 + eG K Dl) + 1
theorem two_pow_ge (x : ℕ) : x ≤ 2 ^ x := (Nat.lt_two_pow_self).le
theorem g1_le (K Dl : ℕ) : g1 K Dl ≤ 2 ^ e1 K Dl := by
  unfold g1 e1
  calc K * (2 * K * Dl + 1) ^ K ≤ 2 ^ K * (2 ^ (2 * K * Dl + 1)) ^ K :=
        Nat.mul_le_mul (two_pow_ge K) (Nat.pow_le_pow_left (two_pow_ge _) _)
    _ = 2 ^ (K * (2 * K * Dl + 2)) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
theorem gb_le (K Dl : ℕ) : graverBound K Dl ≤ 2 ^ eG K Dl := by
  have h1 := g1_le K Dl
  unfold graverBound
  obtain ⟨g, hg⟩ : ∃ g, g = g1 K Dl := ⟨_, rfl⟩
  rw [← hg]; rw [← hg] at h1
  have hbase : 2 * K * (K * Dl * g) + 1 ≤ 2 ^ (2 * K * K * Dl + 2 + e1 K Dl) := by
    have a1 : 2 * K * (K * Dl * g) + 1 ≤ (2 * K * K * Dl + 1) * (g + 1) := by
      have : 2 * K * (K * Dl * g) = (2 * K * K * Dl) * g := by ring
      rw [this]; generalize 2 * K * K * Dl = A; nlinarith [Nat.zero_le A, Nat.zero_le g]
    have a2 : g + 1 ≤ 2 ^ (e1 K Dl + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := e1 K Dl); omega
    calc 2 * K * (K * Dl * g) + 1 ≤ (2 * K * K * Dl + 1) * (g + 1) := a1
      _ ≤ 2 ^ (2 * K * K * Dl + 1) * 2 ^ (e1 K Dl + 1) := Nat.mul_le_mul (two_pow_ge _) a2
      _ = 2 ^ (2 * K * K * Dl + 2 + e1 K Dl) := by rw [← pow_add]; congr 1; ring
  calc (2 * K * (K * Dl * g) + 1) ^ K * g
      ≤ (2 ^ (2 * K * K * Dl + 2 + e1 K Dl)) ^ K * 2 ^ e1 K Dl :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) h1
    _ = 2 ^ eG K Dl := by unfold eG; rw [← pow_mul, ← pow_add]; congr 1; ring
theorem dp_lt (K Dl : ℕ) : dpNeed K Dl (graverBound K Dl) < 2 ^ EE K Dl := by
  have h1 := gb_le K Dl
  unfold dpNeed
  obtain ⟨G, hG⟩ : ∃ G, G = graverBound K Dl := ⟨_, rfl⟩
  rw [← hG]; rw [← hG] at h1
  have hbase : 2 * (Dl + 1) * (G + 1) + 1 ≤ 2 ^ (2 * Dl + 4 + eG K Dl) := by
    have a1 : 2 * (Dl + 1) * (G + 1) + 1 ≤ (2 * Dl + 3) * (G + 1) := by nlinarith
    have a2 : G + 1 ≤ 2 ^ (eG K Dl + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := eG K Dl); omega
    calc 2 * (Dl + 1) * (G + 1) + 1 ≤ (2 * Dl + 3) * (G + 1) := a1
      _ ≤ 2 ^ (2 * Dl + 3) * 2 ^ (eG K Dl + 1) := Nat.mul_le_mul (two_pow_ge _) a2
      _ = 2 ^ (2 * Dl + 4 + eG K Dl) := by rw [← pow_add]; congr 1; ring
  calc (2 * (Dl + 1) * (G + 1) + 1) ^ (K + 2) ≤ (2 ^ (2 * Dl + 4 + eG K Dl)) ^ (K + 2) :=
        Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((K + 2) * (2 * Dl + 4 + eG K Dl)) := by rw [← pow_mul]; congr 1; ring
    _ < 2 ^ EE K Dl := by unfold EE; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
theorem kap_le (k Δ : ℕ) : kap k Δ ≤ EE (3 * k) (Δ + 1) := by
  unfold kap; rw [Nat.size_le]; exact dp_lt _ _
theorem K_le_EE (K Dl : ℕ) : K + 2 ≤ EE K Dl := by
  unfold EE; nlinarith
def kp (C k Δ : ℕ) : ℕ := (C + 1) * EE (3 * (3 * k)) (max Δ 1 + 1)
def outF (C : ℕ) (x : (ℕ × ℕ) × List Unit) : ℕ :=
  C * PARSE.powL (2, C * PARSE.kapL ((3 * x.1.1, max x.1.2 1), x.2), x.2)
theorem outF_poly (C : ℕ) : Poly (outF C) := by
  unfold outF
  have hk : Poly (fun x : (ℕ × ℕ) × List Unit => 3 * x.1.1) :=
    PARSE.pmul (Automatic.Poly.const 3) PARSE.hk_poly
  have hK : Poly (fun x : (ℕ × ℕ) × List Unit => PARSE.kapL ((3 * x.1.1, max x.1.2 1), x.2)) :=
    Poly.comp PARSE.kapL_poly (Poly.pair (Poly.pair hk (max1_poly PARSE.hd_poly)) PARSE.hp_poly)
  exact PARSE.pmul (Automatic.Poly.const C) (Poly.comp PARSE.powL_poly
    (Poly.pair (Automatic.Poly.const 2) (Poly.pair (PARSE.pmul (Automatic.Poly.const C) hK)
      PARSE.hp_poly)))
theorem outF_eq (C k Δ : ℕ) :
    outF C ((k, Δ), List.replicate (2 ^ kp C k Δ) ()) = C * 2 ^ (C * kap (3 * k) (max Δ 1)) := by
  have hl : (List.replicate (2 ^ kp C k Δ) ()).length = 2 ^ kp C k Δ := List.length_replicate
  have hE := K_le_EE (3 * (3 * k)) (max Δ 1 + 1)
  have hkp : EE (3 * (3 * k)) (max Δ 1 + 1) ≤ kp C k Δ := by unfold kp; nlinarith
  have hpow := two_pow_ge (kp C k Δ)
  have hkap : PARSE.kapL ((3 * k, max Δ 1), List.replicate (2 ^ kp C k Δ) ()) =
      kap (3 * k) (max Δ 1) := PARSE.kapL_eq _ _ _ (by omega)
  have hCk : C * kap (3 * k) (max Δ 1) ≤ 2 ^ kp C k Δ := by
    have := kap_le (3 * k) (max Δ 1)
    have : C * kap (3 * k) (max Δ 1) ≤ (C + 1) * EE (3 * (3 * k)) (max Δ 1 + 1) :=
      Nat.mul_le_mul (by omega) this
    unfold kp at hpow ⊢; omega
  unfold outF; simp only; rw [hkap, PARSE.powL_eq (by omega)]
def kfC (C : ℕ) (w : List Bool) : ℕ := kp C (PARSE.rd w).1 (PARSE.rd (PARSE.rd w).2).1
theorem kfC_poly (C : ℕ) : Poly (kfC C) := by
  have hk : Poly (fun w : List Bool => (PARSE.rd w).1) := PARSE.rd1_poly
  have hd : Poly (fun w : List Bool => (PARSE.rd (PARSE.rd w).2).1) :=
    Poly.comp (f := fun w : List Bool => (PARSE.rd w).1) (g := fun w : List Bool => (PARSE.rd w).2)
      PARSE.rd1_poly PARSE.rd2_poly
  have c : ∀ n : ℕ, Poly (fun _ : List Bool => n) := fun n => Automatic.Poly.const n
  have hK : Poly (fun w => 3 * (3 * (PARSE.rd w).1)) := PARSE.pmul (c 3) (PARSE.pmul (c 3) hk)
  have hDl : Poly (fun w => max (PARSE.rd (PARSE.rd w).2).1 1 + 1) := PARSE.padd (max1_poly hd) (c 1)
  have he1 : Poly (fun w => e1 (3 * (3 * (PARSE.rd w).1)) (max (PARSE.rd (PARSE.rd w).2).1 1 + 1)) := by
    unfold e1; exact PARSE.pmul hK (PARSE.padd (PARSE.pmul (PARSE.pmul (c 2) hK) hDl) (c 2))
  have heG : Poly (fun w => eG (3 * (3 * (PARSE.rd w).1)) (max (PARSE.rd (PARSE.rd w).2).1 1 + 1)) := by
    unfold eG
    exact PARSE.padd (PARSE.pmul hK (PARSE.padd (PARSE.padd
      (PARSE.pmul (PARSE.pmul (PARSE.pmul (c 2) hK) hK) hDl) (c 2)) he1)) he1
  have hE : Poly (fun w => EE (3 * (3 * (PARSE.rd w).1)) (max (PARSE.rd (PARSE.rd w).2).1 1 + 1)) := by
    unfold EE
    exact PARSE.padd (PARSE.pmul (PARSE.padd hK (c 2))
      (PARSE.padd (PARSE.padd (PARSE.pmul (c 2) hDl) (c 4)) heG)) (c 1)
  unfold kfC kp
  exact PARSE.pmul (c (C + 1)) hE
def fF (C : ℕ) (x : List Bool × List Unit) : List Bool :=
  PARSE.encN (outF C (((PARSE.rd x.1).1, (PARSE.rd (PARSE.rd x.1).2).1), x.2))
theorem fF_poly (C : ℕ) : Poly (fF C) := by
  have a1 : Poly (fun x : List Bool × List Unit => (PARSE.rd x.1).1) :=
    Poly.comp (f := fun w : List Bool => (PARSE.rd w).1) PARSE.rd1_poly Poly.fst
  have a2 : Poly (fun x : List Bool × List Unit => (PARSE.rd (PARSE.rd x.1).2).1) :=
    Poly.comp (f := fun w : List Bool => (PARSE.rd (PARSE.rd w).2).1)
      (Poly.comp (f := fun w : List Bool => (PARSE.rd w).1) (g := fun w : List Bool => (PARSE.rd w).2)
        PARSE.rd1_poly PARSE.rd2_poly) Poly.fst
  have h1 : Poly (fun x : List Bool × List Unit =>
      (((PARSE.rd x.1).1, (PARSE.rd (PARSE.rd x.1).2).1), x.2)) := Poly.pair (Poly.pair a1 a2) Poly.snd
  unfold fF
  exact Poly.comp PARSE.encN_poly (Poly.comp (outF_poly C) h1)
end FourBlockIP350.VW.A
namespace FourBlockIP350.VW
open FourBlockIP350.Main FourBlockIP350.NF OAI.MetricKMedian.Binary
  OAI.MetricKMedian.Binary.Automatic
theorem parseFB_exists' : ∃ parse : List Bool → FBData, Automatic.Poly parse ∧
    ∀ (k n : ℕ) (I : FourBlock k n) (x : ZVec k), 0 < k → 0 < n →
      parse (encFourBlock I ++ encVector (List.finRange k) x) = fbData I x :=
  ⟨A.pfb, A.pfb_poly, fun _ _ I x _ _ => A.pfb_enc I x⟩
theorem kfVW_exists' : ∃ kf : List Bool → ℕ, Automatic.Poly kf ∧
    ∀ (k n : ℕ) (I : FourBlock k n) (x : ZVec k), 0 < k → 0 < n →
      kf (encFourBlock I ++ encVector (List.finRange k) x) =
        kap (3 * k) (max (maxEntry I.localPart) 1) :=
  ⟨A.kfw, A.kfw_poly, fun _ _ I x hk _ => A.kfw_enc I x hk⟩
theorem fVW_computable' (C : ℕ) :
    ComputablePairFunction (fun k Δ => C * 2 ^ (C * kap (3 * k) (max Δ 1))) := by
  apply FourBlockIP350.Main.Bridge.computablePair_of_poly
    (fun k Δ => C * 2 ^ (C * kap (3 * k) (max Δ 1)))
    (fun x => A.kp C x.1 x.2) (A.kfC C) (A.kfC_poly C)
  · intro a b
    unfold A.kfC
    rw [PARSE.rd_encNat, PARSE.rd_encNat']
  · exact A.fF_poly C
  · intro a b
    unfold A.fF
    rw [PARSE.rd_encNat, PARSE.rd_encNat']
    simp only
    rw [A.outF_eq, PARSE.encN_eq]
end FourBlockIP350.VW
namespace FourBlockIP350.VW.B
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open FourBlockIP350.Main FourBlockIP350.NF FourBlockIP350.VW
section prim
variable {α : Type} [Coding α]
@[fun_prop] theorem decide_and_c {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Poly (fun x => decide (p x))) (hq : Poly (fun x => decide (q x))) :
    Poly (fun x => decide (p x ∧ q x)) := by
  simp only [Bool.decide_and]; fun_prop
@[fun_prop] theorem nat_div_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x / g x) :=
  Automatic.Poly.comp PARSE.nat_div_poly (Automatic.Poly.pair hf hg)
@[fun_prop] theorem nat_mod_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x % g x) := by
  have e : (fun x => f x % g x) = fun x => f x - g x * (f x / g x) := by
    funext x; exact Nat.mod_def _ _
  rw [e]; fun_prop
end prim
def kL (d : FBData) : List Unit := (d.2.2.2.2.2.2.2.take d.1).map (fun _ => ())
def nL (d : FBData) : List Unit := (d.2.2.2.1.take d.2.1).map (fun _ => ())
def nkL (d : FBData) : List Unit := (nL d).flatMap (fun _ => kL d)
theorem kc_len (d : FBData) : kc d = (kL d).length := by simp [kc, kL]
theorem ncap_len (d : FBData) : ncap d = (nL d).length := by simp [ncap, nL]
theorem nk_len (d : FBData) : ncap d * kc d = (nkL d).length := by
  rw [nkL, PARSE.flatMap_length_const _ (kL d).length (fun _ => rfl), kc_len, ncap_len]
theorem r_k (d : FBData) : List.range (kc d) = List.range (kL d).length := by rw [kc_len]
theorem r_3k (d : FBData) : List.range (3 * kc d) = List.range (kL d ++ kL d ++ kL d).length := by
  rw [kc_len]; simp only [List.length_append]; ring_nf
theorem r_n1 (d : FBData) : List.range (ncap d + 1) = List.range (() :: nL d).length := by
  rw [ncap_len]; rfl
theorem r_nk (d : FBData) : List.range (ncap d * kc d) = List.range (nkL d).length := by
  rw [nk_len]
theorem r_D (d : FBData) : List.range (dimN d) = List.range (kL d ++ nkL d).length := by
  rw [dimN, nk_len, kc_len, List.length_append]
section comp
variable {α : Type} [Coding α]
@[fun_prop] theorem kL_c {f : α → FBData} (hf : Poly f) : Poly (fun x => kL (f x)) := by
  unfold kL; fun_prop
@[fun_prop] theorem nL_c {f : α → FBData} (hf : Poly f) : Poly (fun x => nL (f x)) := by
  unfold nL; fun_prop
@[fun_prop] theorem nkL_c {f : α → FBData} (hf : Poly f) : Poly (fun x => nkL (f x)) := by
  unfold nkL; fun_prop
@[fun_prop] theorem kc_c {f : α → FBData} (hf : Poly f) : Poly (fun x => kc (f x)) := by
  unfold kc; fun_prop
@[fun_prop] theorem ncap_c {f : α → FBData} (hf : Poly f) : Poly (fun x => ncap (f x)) := by
  unfold ncap; fun_prop
@[fun_prop] theorem dimN_c {f : α → FBData} (hf : Poly f) : Poly (fun x => dimN (f x)) := by
  unfold dimN; fun_prop
variable {f : α → FBData} {r c : α → ℕ}
@[fun_prop] theorem Mget_c (hf : Poly f) (hr : Poly r) (hc : Poly c) :
    Poly (fun x => Mget (f x) (r x) (c x)) := by
  unfold Mget; simp only [List.getD_eq_getElem?_getD]; fun_prop
@[fun_prop] theorem bget_c (hf : Poly f) (hr : Poly r) : Poly (fun x => bget (f x) (r x)) := by
  unfold bget; simp only [List.getD_eq_getElem?_getD]; fun_prop
@[fun_prop] theorem cget_c (hf : Poly f) (hr : Poly r) : Poly (fun x => cget (f x) (r x)) := by
  unfold cget; simp only [List.getD_eq_getElem?_getD]; fun_prop
@[fun_prop] theorem loget_c (hf : Poly f) (hr : Poly r) : Poly (fun x => loget (f x) (r x)) := by
  unfold loget; simp only [List.getD_eq_getElem?_getD]; fun_prop
@[fun_prop] theorem higet_c (hf : Poly f) (hr : Poly r) : Poly (fun x => higet (f x) (r x)) := by
  unfold higet; simp only [List.getD_eq_getElem?_getD]; fun_prop
@[fun_prop] theorem xget_c (hf : Poly f) (hr : Poly r) : Poly (fun x => xget (f x) (r x)) := by
  unfold xget; simp only [List.getD_eq_getElem?_getD]; fun_prop
@[fun_prop] theorem zxL_c (hf : Poly f) (hr : Poly r) : Poly (fun x => zxL (f x) (r x)) := by
  unfold zxL; simp only [r_k]; fun_prop
@[fun_prop] theorem elL_c (hf : Poly f) (hr : Poly r) : Poly (fun x => elL (f x) (r x)) := by
  unfold elL; simp only [r_nk]; fun_prop
@[fun_prop] theorem eaL_c (hf : Poly f) (hr : Poly r) : Poly (fun x => eaL (f x) (r x)) := by
  unfold eaL; simp only [r_nk]; fun_prop
@[fun_prop] theorem rhsL_c (hf : Poly f) (hr : Poly r) : Poly (fun x => rhsL (f x) (r x)) := by
  unfold rhsL; fun_prop
@[fun_prop] theorem sL_c (hf : Poly f) (hr : Poly r) : Poly (fun x => sL (f x) (r x)) := by
  unfold sL; fun_prop
@[fun_prop] theorem penL_c (hf : Poly f) : Poly (fun x => penL (f x)) := by
  unfold penL; simp only [r_D]; fun_prop
@[fun_prop] theorem c0L_c (hf : Poly f) : Poly (fun x => c0L (f x)) := by
  unfold c0L; simp only [r_k]; fun_prop
@[fun_prop] theorem vwB_c (hf : Poly f) (hr : Poly r) : Poly (fun x => vwB (f x) (r x)) := by
  unfold vwB; simp only [r_3k]; fun_prop
@[fun_prop] theorem vwD_c (hf : Poly f) (hr : Poly r) : Poly (fun x => vwD (f x) (r x)) := by
  unfold vwD; simp only [r_3k]; fun_prop
@[fun_prop] theorem vwb_c (hf : Poly f) : Poly (fun x => vwb (f x)) := by
  unfold vwb; simp only [r_3k, r_n1]; fun_prop
@[fun_prop] theorem vwc_c (hf : Poly f) : Poly (fun x => vwc (f x)) := by
  unfold vwc; simp only [r_3k, r_n1]; fun_prop
@[fun_prop] theorem vwlo_c (hf : Poly f) : Poly (fun x => vwlo (f x)) := by
  unfold vwlo; simp only [r_3k, r_n1]; fun_prop
@[fun_prop] theorem vwhi_c (hf : Poly f) : Poly (fun x => vwhi (f x)) := by
  unfold vwhi; simp only [r_3k, r_n1]; fun_prop
@[fun_prop] theorem vwInst_c (hf : Poly f) : Poly (fun x => vwInst (f x)) := by
  unfold vwInst; simp only [r_n1]; fun_prop
end comp
theorem buildVW_poly' : Automatic.Poly buildVW := by
  have : Poly (fun d : FBData => (kc d, ncap d, vwInst d, c0L d)) := by fun_prop
  exact this
theorem yPartL_eq (k n : ℕ) (z : List ℤ) :
    yPartL k n z = (List.range (z.take n).length).flatMap fun i => (z.drop (i * (3 * k))).take k := by
  unfold yPartL; rw [List.length_take]
theorem outVW_poly' : Automatic.Poly
    (fun p : (ℕ × ℕ × ℤ) × (Bool × List ℤ × ℤ) => outVW p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  unfold outVW
  simp only [yPartL_eq, ← PARSE.encI_eq, ← PARSE.encLI_eq]
  fun_prop
end FourBlockIP350.VW.B
namespace FourBlockIP350.VW.B
open FourBlockIP350.Main FourBlockIP350.NF FourBlockIP350.VW
open scoped BigOperators
theorem range_flatMap_finRange {β : Type} {n : ℕ} (F : ℕ → List β) (G : Fin n → List β)
    (h : ∀ i : Fin n, F i = G i) : (List.range n).flatMap F = (List.finRange n).flatMap G := by
  rw [List.flatMap_def, List.flatMap_def, PARSE.range_map_finRange F G h]
theorem sum_range_fin (k : ℕ) (g : ℕ → ℤ) (G : Fin k → ℤ) (h : ∀ i : Fin k, g i = G i) :
    ((List.range k).map g).sum = ∑ i, G i := by
  rw [PARSE.range_map_finRange g G h, Fin.sum_univ_def]
theorem sum_range_mul (n k : ℕ) (g : ℕ → ℤ) :
    ((List.range (n * k)).map g).sum = ∑ i : Fin n, ∑ b : Fin k, g (i * k + b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1) * k = n * k + k by ring, List.range_add, List.map_append, List.sum_append,
      ih, Fin.sum_univ_castSucc, List.map_map]
    congr 1
    rw [sum_range_fin k _ (fun b => g (n * k + b)) (fun b => rfl)]
    simp
theorem getD_map_some {α : Type} (l : List α) (f : α → ℤ) (R : ℕ) (a : α) (h : l[R]? = some a) :
    (l.map f).getD R 0 = f a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, h]
theorem finRange_getD {k : ℕ} (x : Fin k → ℤ) (b : ℕ) (hb : b < k) :
    ((List.finRange k).map x).getD b 0 = x ⟨b, hb⟩ := by
  apply getD_map_some
  rw [List.getElem?_eq_getElem (by simpa using hb)]
  simp
theorem encAnsL_opt' {V : Type} (order : List V) (r : Bool × List ℤ × ℤ) (z : V → ℤ) (v : ℤ)
    (h : encAnsL r = encAnswer order (Answer.optimum z v)) :
    r = (true, order.map z, v) := by
  obtain ⟨b, l, w⟩ := r
  cases b with
  | false => simp [encAnsL, encAnswer] at h
  | true =>
    have h' : encList encInt l ++ encInt w = encList encInt (order.map z) ++ encInt v := by
      simpa [encAnsL, encAnswer, encVector] using h
    have h1 := PARSE.rdL_enc (encList encInt l ++ encInt w) l (encInt w) (by
      rw [List.length_append]; have := PARSE.le_encList l; omega)
    have h2 := PARSE.rdL_enc (encList encInt l ++ encInt w) (order.map z) (encInt v) (by
      rw [h', List.length_append]; have := PARSE.le_encList (order.map z); omega)
    rw [← h', h1] at h2
    simp only [Prod.mk.injEq] at h2
    obtain ⟨hl, hw⟩ := h2
    have e1 := PARSE.rdI_enc w []
    have e2 := PARSE.rdI_enc v []
    rw [hw] at e1
    rw [e1] at e2
    simp only [Prod.mk.injEq] at e2
    rw [hl, e2.1]
theorem yPartL_spec' {k n : ℕ} (z : LocalCol (3 * k) (n + 1) → ℤ) :
    yPartL k n (vecOf z) = (localOrder k n).map (yOf z) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp [yPartL, localOrder, List.flatMap_def]
  have hlen : (vecOf z).length = (n + 1) * (3 * k) := by
    unfold vecOf; rw [List.length_map, PARSE.localOrder_length]
  have hmin : min n (vecOf z).length = n := by
    rw [hlen]; apply min_eq_left; nlinarith
  unfold yPartL
  rw [hmin, localOrder, List.map_flatMap]
  apply range_flatMap_finRange
  intro i
  rw [List.map_map]
  apply List.ext_getElem (by
    simp only [List.length_take, List.length_drop, List.length_map, List.length_finRange, hlen]
    have hi := i.isLt
    have : (i : ℕ) * (3 * k) + 3 * k ≤ (n + 1) * (3 * k) := by nlinarith
    generalize (i : ℕ) * (3 * k) = A at this ⊢
    generalize (n + 1) * (3 * k) = B at this ⊢
    omega)
  intro b h1 h2
  simp only [List.length_map, List.length_finRange] at h2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_finRange,
    Function.comp_apply]
  have hi : (i : ℕ) < n + 1 := by omega
  have hb : b < 3 * k := by omega
  have hget := PARSE.localOrder_get (3 * k) (n + 1) i b hi hb
  have hidx : i * (3 * k) + b < (localOrder (3 * k) (n + 1)).length := by
    rw [PARSE.localOrder_length]; nlinarith
  rw [List.getElem?_eq_getElem hidx] at hget
  simp only [Option.some.injEq] at hget
  unfold vecOf
  rw [List.getElem_map]
  simp only [hget, yOf]
  rfl
theorem B_le {k n : ℕ} (Q : NFold k n) (i : Fin n) (a b : Fin k) :
    (Q.B i a b).natAbs ≤ maxEntry Q := by
  have := Finset.le_sup (f := fun p : Fin n × Fin k × Fin k =>
    max (Q.B p.1 p.2.1 p.2.2).natAbs (Q.D p.1 p.2.1 p.2.2).natAbs) (Finset.mem_univ (i, a, b))
  exact le_trans (le_max_left _ _) this
theorem D_le {k n : ℕ} (Q : NFold k n) (i : Fin n) (a b : Fin k) :
    (Q.D i a b).natAbs ≤ maxEntry Q := by
  have := Finset.le_sup (f := fun p : Fin n × Fin k × Fin k =>
    max (Q.B p.1 p.2.1 p.2.2).natAbs (Q.D p.1 p.2.1 p.2.2).natAbs) (Finset.mem_univ (i, a, b))
  exact le_trans (le_max_right _ _) this
theorem vwQ_maxEntry' {k n : ℕ} (I : FourBlock k n) (x : ZVec k) :
    maxEntry (vwQ I x).blocks ≤ max (maxEntry I.localPart) 1 := by
  apply Finset.sup_le
  rintro ⟨i, a, b⟩ _
  have hB := B_le I.localPart
  have hD := D_le I.localPart
  apply max_le
  · show ((vwBlocks I).B i a b).natAbs ≤ max (maxEntry I.localPart) 1
    simp only [vwBlocks]
    split_ifs <;> simp [hB]
  · show ((vwBlocks I).D i a b).natAbs ≤ max (maxEntry I.localPart) 1
    simp only [vwBlocks]
    split_ifs <;> simp [hD]
section spec
variable {k n : ℕ} (I : FourBlock k n) (x : ZVec k)
theorem kc_fb : kc (fbData I x) = k := by simp [kc, fbData]
theorem ncap_fb (hk : 0 < k) : ncap (fbData I x) = n := by
  simp only [ncap, fbData, List.length_map, PARSE.blockOrder_length]
  apply min_eq_left; nlinarith
theorem dimN_fb (hk : 0 < k) : dimN (fbData I x) = k + n * k := by
  rw [dimN, kc_fb, ncap_fb I x hk]
theorem bo_lt {R : ℕ} {r : BlockRow k n} (h : (blockOrder k n)[R]? = some r) :
    R < k + n * k := by
  rw [← PARSE.blockOrder_length]
  exact (List.getElem?_eq_some_iff.1 h).1
theorem Mget_fb (hk : 0 < k) {R C : ℕ} {r j : BlockRow k n}
    (hR : (blockOrder k n)[R]? = some r) (hC : (blockOrder k n)[C]? = some j) :
    Mget (fbData I x) R C = I.program.matrix r j := by
  unfold Mget
  rw [dimN_fb I x hk]
  simp only [fbData]
  rw [List.getD_eq_getElem?_getD,
    PARSE.flatMap_getElem? _ (k + n * k) (by intro a; simp [PARSE.blockOrder_length]) (bo_lt hC),
    hR]
  simp [List.getElem?_map, hC]
theorem bget_fb {R : ℕ} {r : BlockRow k n} (h : (blockOrder k n)[R]? = some r) :
    bget (fbData I x) R = I.b r := getD_map_some _ _ _ _ h
theorem cget_fb {R : ℕ} {r : BlockRow k n} (h : (blockOrder k n)[R]? = some r) :
    cget (fbData I x) R = I.c r := getD_map_some _ _ _ _ h
theorem loget_fb {R : ℕ} {r : BlockRow k n} (h : (blockOrder k n)[R]? = some r) :
    loget (fbData I x) R = lo I r := getD_map_some _ _ _ _ h
theorem higet_fb {R : ℕ} {r : BlockRow k n} (h : (blockOrder k n)[R]? = some r) :
    higet (fbData I x) R = hi I r := getD_map_some _ _ _ _ h
theorem xget_fb (b : ℕ) (hb : b < k) : xget (fbData I x) b = x ⟨b, hb⟩ :=
  finRange_getD x b hb
theorem bo_some' (i : Fin n) (b : Fin k) :
    (blockOrder k n)[k + (i * k + b)]? = some (some i, b) := by
  rw [← add_assoc, PARSE.blockOrder_get_some k n i b i.isLt b.isLt]
theorem bo_none' (b : Fin k) : (blockOrder k n)[(b : ℕ)]? = some (none, b) :=
  PARSE.blockOrder_get_none k n b b.isLt
theorem zxL_fb (hk : 0 < k) {R : ℕ} {r : BlockRow k n} (h : (blockOrder k n)[R]? = some r) :
    zxL (fbData I x) R = I.Z.mulVec x r := by
  unfold zxL
  rw [kc_fb, sum_range_fin k _ (fun b => I.Z r b * x b)]
  · rfl
  intro b
  rw [Mget_fb I x hk h (bo_none' b), xget_fb I x b b.isLt]
  rfl
theorem elL_fb (hk : 0 < k) {R : ℕ} {r : BlockRow k n} (h : (blockOrder k n)[R]? = some r) :
    elL (fbData I x) R =
      ∑ j : LocalCol k n, I.localPart.matrix r j * lo I (some j.1, j.2) := by
  unfold elL
  rw [kc_fb, ncap_fb I x hk, sum_range_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro b _
  rw [Mget_fb I x hk h (bo_some' i b), loget_fb I x (bo_some' i b)]
  rfl
theorem eaL_fb (hk : 0 < k) {R : ℕ} {r : BlockRow k n} (h : (blockOrder k n)[R]? = some r) :
    eaL (fbData I x) R =
      ∑ j : LocalCol k n, |I.localPart.matrix r j| * (hi I (some j.1, j.2) - lo I (some j.1, j.2)) := by
  unfold eaL
  rw [kc_fb, ncap_fb I x hk, sum_range_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro b _
  rw [Mget_fb I x hk h (bo_some' i b), loget_fb I x (bo_some' i b), higet_fb I x (bo_some' i b)]
  rfl
theorem rhsL_fb (hk : 0 < k) {R : ℕ} {r : BlockRow k n} (h : (blockOrder k n)[R]? = some r) :
    rhsL (fbData I x) R = rhsF I x r := by
  unfold rhsL rhsF
  rw [bget_fb I x h, zxL_fb I x hk h]
  rfl
theorem sL_fb (hk : 0 < k) {R : ℕ} {r : BlockRow k n} (h : (blockOrder k n)[R]? = some r) :
    sL (fbData I x) R = slackF I x r := by
  unfold sL slackF
  rw [rhsL_fb I x hk h, elL_fb I x hk h, eaL_fb I x hk h]
theorem penL_fb (hk : 0 < k) : penL (fbData I x) = penaltyCoefficient I := by
  unfold penL penaltyCoefficient variation
  rw [dimN_fb I x hk, List.range_add, List.map_append, List.sum_append, List.map_map,
    sum_range_mul, sum_range_fin k _ (fun b => |I.c (none, b)| * (hi I (none, b) - lo I (none, b)))]
  · rw [Fintype.sum_prod_type, Fintype.sum_option]
    congr 1; congr 1
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro b _
    simp only [Function.comp_apply]
    rw [cget_fb I x (bo_some' i b), higet_fb I x (bo_some' i b), loget_fb I x (bo_some' i b)]
  · intro b
    rw [cget_fb I x (bo_none' b), higet_fb I x (bo_none' b), loget_fb I x (bo_none' b)]
theorem c0L_fb : c0L (fbData I x) = c0x I x := by
  unfold c0L c0x
  rw [kc_fb, sum_range_fin k _ (fun b => I.c (none, b) * x b)]
  intro b
  rw [cget_fb I x (bo_none' b), xget_fb I x b b.isLt]
end spec
section spec2
variable {k n : ℕ} (I : FourBlock k n) (x : ZVec k)
theorem vwB_fb (hk : 0 < k) (i : Fin (n + 1)) :
    vwB (fbData I x) i = matL ((vwBlocks I).B i) := by
  unfold vwB matL
  rw [kc_fb, ncap_fb I x hk]
  apply PARSE.range_map_finRange; intro a
  apply PARSE.range_map_finRange; intro b
  simp only [vwBlocks]
  by_cases hi : (i : ℕ) < n
  · rw [if_pos hi, dif_pos hi]
    by_cases ha : (a : ℕ) < k
    · by_cases hb : (b : ℕ) < k
      · rw [if_pos ⟨ha, hb⟩, dif_pos ha, dif_pos hb,
          Mget_fb I x hk (PARSE.blockOrder_get_none k n a ha)
            (PARSE.blockOrder_get_some k n i b hi hb)]
        rfl
      · rw [if_neg (fun h => hb h.2), dif_pos ha, dif_neg hb]
    · rw [if_neg (fun h => ha h.1), dif_neg ha]
  · rw [if_neg hi, dif_neg hi]
theorem vwD_fb (hk : 0 < k) (i : Fin (n + 1)) :
    vwD (fbData I x) i = matL ((vwBlocks I).D i) := by
  unfold vwD matL
  rw [kc_fb, ncap_fb I x hk]
  apply PARSE.range_map_finRange; intro a
  apply PARSE.range_map_finRange; intro b
  simp only [vwBlocks]
  by_cases hi : (i : ℕ) < n
  · rw [dif_pos hi]
    by_cases ha : (a : ℕ) < k
    · rw [if_pos ⟨hi, ha⟩, dif_pos ha]
      by_cases hb : (b : ℕ) < k
      · rw [if_pos hb, dif_pos hb,
          Mget_fb I x hk (PARSE.blockOrder_get_some k n i a hi ha)
            (PARSE.blockOrder_get_some k n i b hi hb)]
        simp [FourBlock.program, NFold.matrix]
      · rw [if_neg hb, dif_neg hb]
    · rw [if_neg (fun h => ha h.2), dif_neg ha]
  · rw [if_neg (fun h => hi h.1), dif_neg hi]
theorem vwb_fb (hk : 0 < k) :
    vwb (fbData I x) = (blockOrder (3 * k) (n + 1)).map (vwQ I x).b := by
  unfold vwb blockOrder
  rw [List.map_append, List.map_map, List.map_flatMap, kc_fb, ncap_fb I x hk]
  congr 1
  · apply PARSE.range_map_finRange; intro a
    simp only [vwQ, Function.comp_apply]
    by_cases ha : (a : ℕ) < k
    · rw [if_pos ha, dif_pos ha, rhsL_fb I x hk (PARSE.blockOrder_get_none k n a ha)]
    · rw [if_neg ha, dif_neg ha]
  · apply range_flatMap_finRange; intro i
    rw [List.map_map]
    apply PARSE.range_map_finRange; intro a
    simp only [vwQ, Function.comp_apply]
    by_cases ha : (a : ℕ) < k
    · rw [dif_pos ha]
      by_cases hi : (i : ℕ) < n
      · rw [if_pos ⟨hi, ha⟩, dif_pos hi, rhsL_fb I x hk (PARSE.blockOrder_get_some k n i a hi ha)]
      · rw [if_neg (fun h => hi h.1), dif_neg hi]
    · rw [if_neg (fun h => ha h.2), dif_neg ha]
theorem vwc_fb (hk : 0 < k) : vwc (fbData I x) = vecOf (vwQ I x).c := by
  unfold vwc vecOf localOrder
  rw [List.map_flatMap, kc_fb, ncap_fb I x hk]
  apply range_flatMap_finRange; intro i
  rw [List.map_map]
  apply PARSE.range_map_finRange; intro b
  simp only [vwQ, Function.comp_apply]
  by_cases hi : (i : ℕ) < n
  · rw [if_pos hi, dif_pos hi]
    by_cases hb : (b : ℕ) < k
    · rw [if_pos hb, dif_pos hb, cget_fb I x (PARSE.blockOrder_get_some k n i b hi hb)]
    · rw [if_neg hb, dif_neg hb, penL_fb I x hk]
  · rw [if_neg hi, dif_neg hi]
    by_cases hb : (b : ℕ) < 2 * k
    · rw [if_pos hb, if_pos hb, penL_fb I x hk]
    · rw [if_neg hb, if_neg hb]
theorem vwlo_fb (hk : 0 < k) : vwlo (fbData I x) = vecOf (vwQ I x).lower := by
  unfold vwlo vecOf localOrder
  rw [List.map_flatMap, kc_fb, ncap_fb I x hk]
  apply range_flatMap_finRange; intro i
  rw [List.map_map]
  apply PARSE.range_map_finRange; intro b
  simp only [vwQ, Function.comp_apply]
  by_cases hi : (i : ℕ) < n
  · rw [dif_pos hi]
    by_cases hb : (b : ℕ) < k
    · rw [if_pos ⟨hi, hb⟩, dif_pos hb, loget_fb I x (PARSE.blockOrder_get_some k n i b hi hb)]
    · rw [if_neg (fun h => hb h.2), dif_neg hb]
  · rw [if_neg (fun h => hi h.1), dif_neg hi]
theorem vwhi_fb (hk : 0 < k) : vwhi (fbData I x) = vecOf (vwQ I x).upper := by
  unfold vwhi vecOf localOrder
  rw [List.map_flatMap, kc_fb, ncap_fb I x hk]
  apply range_flatMap_finRange; intro i
  rw [List.map_map]
  apply PARSE.range_map_finRange; intro b
  simp only [vwQ, Function.comp_apply]
  by_cases hi : (i : ℕ) < n
  · rw [if_pos hi, dif_pos hi]
    by_cases hb : (b : ℕ) < k
    · rw [if_pos hb, dif_pos hb, higet_fb I x (PARSE.blockOrder_get_some k n i b hi hb)]
    · rw [if_neg hb, dif_neg hb,
        sL_fb I x hk (PARSE.blockOrder_get_some k n i ((b : ℕ) % k) hi (Nat.mod_lt _ hk))]
  · rw [if_neg hi, dif_neg hi]
    by_cases hb : (b : ℕ) < 2 * k
    · rw [if_pos hb, if_pos hb,
        sL_fb I x hk (PARSE.blockOrder_get_none k n ((b : ℕ) % k) (Nat.mod_lt _ hk))]
    · rw [if_neg hb, if_neg hb]
theorem buildVW_spec' (hk : 0 < k) (_hn : 0 < n) :
    buildVW (fbData I x) = (k, n, instData (vwQ I x), c0x I x) := by
  unfold buildVW vwInst instData
  rw [kc_fb, ncap_fb I x hk, c0L_fb, vwb_fb I x hk, vwc_fb I x hk, vwlo_fb I x hk, vwhi_fb I x hk,
    PARSE.range_map_finRange _ _ (vwB_fb I x hk), PARSE.range_map_finRange _ _ (vwD_fb I x hk)]
  rfl
end spec2
end FourBlockIP350.VW.B
namespace FourBlockIP350.VW
open FourBlockIP350.Main FourBlockIP350.NF OAI.MetricKMedian.Binary
  OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators
theorem buildVW_poly' : Automatic.Poly buildVW := B.buildVW_poly'
theorem outVW_poly' : Automatic.Poly
    (fun p : (ℕ × ℕ × ℤ) × (Bool × List ℤ × ℤ) => outVW p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  B.outVW_poly'
theorem buildVW_spec' {k n : ℕ} (I : FourBlock k n) (x : ZVec k) (hk : 0 < k) (hn : 0 < n) :
    buildVW (fbData I x) = (k, n, instData (vwQ I x), c0x I x) := B.buildVW_spec' I x hk hn
theorem vwQ_maxEntry' {k n : ℕ} (I : FourBlock k n) (x : ZVec k) :
    maxEntry (vwQ I x).blocks ≤ max (maxEntry I.localPart) 1 := B.vwQ_maxEntry' I x
theorem encAnsL_opt' {V : Type} (order : List V) (r : Bool × List ℤ × ℤ) (z : V → ℤ) (v : ℤ)
    (h : encAnsL r = encAnswer order (Answer.optimum z v)) :
    r = (true, order.map z, v) := B.encAnsL_opt' order r z v h
theorem yPartL_spec' {k n : ℕ} (z : LocalCol (3 * k) (n + 1) → ℤ) :
    yPartL k n (vecOf z) = (localOrder k n).map (yOf z) := B.yPartL_spec' z
end FourBlockIP350.VW
namespace FourBlockIP350.VW.C
open FourBlockIP350.Main FourBlockIP350.NF FourBlockIP350.VW
open scoped BigOperators
variable {k n : ℕ}
theorem split3 (f : Fin (3 * k) → ℤ) :
    ∑ b, f b = ∑ a : Fin k, f ⟨a.val, by omega⟩ + ∑ a : Fin k, f ⟨k + a.val, by omega⟩ +
      ∑ a : Fin k, f ⟨2 * k + a.val, by omega⟩ := by
  set g : ℕ → ℤ := fun m => if h : m < 3 * k then f ⟨m, h⟩ else 0 with hg
  have h1 : ∑ b, f b = ∑ b : Fin (3 * k), g b.val := by
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [hg, b.isLt]
  have hk : 3 * k = k + k + k := by ring
  rw [h1, Fin.sum_univ_eq_sum_range g, show Finset.range (3 * k) = Finset.range (k + k + k) by rw [hk],
    Finset.sum_range_add, Finset.sum_range_add,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun m => g (k + m)),
    ← Fin.sum_univ_eq_sum_range (fun m => g (k + k + m))]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      have : a.val < 3 * k := by omega
      simp [hg, this]
    · refine Finset.sum_congr rfl fun a _ => ?_
      have : k + a.val < 3 * k := by omega
      simp [hg, this]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have : k + k + a.val < 3 * k := by omega
    simp only [hg, this, dite_true]
    congr 1; ext; simp; ring
theorem splitN {M : Type} [AddCommMonoid M] (f : Fin (n + 1) → M) :
    ∑ i, f i = ∑ i : Fin n, f ⟨i.val, by omega⟩ + f ⟨n, by omega⟩ := by
  rw [Fin.sum_univ_castSucc]; rfl
def sp (z : LocalCol (3 * k) (n + 1) → ℤ) (r : BlockRow k n) : ℤ :=
  match r.1 with
  | none => z (⟨n, by omega⟩, ⟨r.2.val, by have := r.2.isLt; omega⟩)
  | some i => z (⟨i.val, by have := i.isLt; omega⟩, ⟨k + r.2.val, by have := r.2.isLt; omega⟩)
def sm (z : LocalCol (3 * k) (n + 1) → ℤ) (r : BlockRow k n) : ℤ :=
  match r.1 with
  | none => z (⟨n, by omega⟩, ⟨k + r.2.val, by have := r.2.isLt; omega⟩)
  | some i => z (⟨i.val, by have := i.isLt; omega⟩, ⟨2 * k + r.2.val, by have := r.2.isLt; omega⟩)
theorem row_glob (I : FourBlock k n) (x : ZVec k) (z : LocalCol (3 * k) (n + 1) → ℤ)
    (a : Fin (3 * k)) (ha : a.val < k) :
    (vwQ I x).blocks.matrix.mulVec z (none, a) =
      I.localPart.matrix.mulVec (yOf z) (none, ⟨a.val, ha⟩) + sp z (none, ⟨a.val, ha⟩) -
        sm z (none, ⟨a.val, ha⟩) := by
  have h1 : ∀ b : Fin k, (k + b.val = a.val ↔ False) := fun b => by simp; omega
  have h2 : ∀ b : Fin k, (2 * k + b.val = a.val ↔ False) := fun b => by simp; omega
  have h3 : ∀ b : Fin k, (2 * k + b.val = k + a.val ↔ False) := fun b => by simp; omega
  have h4 : ∀ b : Fin k, (k + b.val = k + a.val ↔ b = ⟨a.val, ha⟩) := fun b => by
    simp [Fin.ext_iff]
  have h5 : ∀ b : Fin k, (b.val = a.val ↔ b = ⟨a.val, ha⟩) := fun b => by simp [Fin.ext_iff]
  have h6 : ∀ b : Fin k, (b.val = k + a.val ↔ False) := fun b => by simp; omega
  have h7 : ∀ b : Fin k, ¬ (2 * k + b.val < k) := fun b => by omega
  have h8 : ∀ b : Fin k, ¬ (k + b.val < k) := fun b => by omega
  simp only [Matrix.mulVec, dotProduct, NFold.matrix, Fintype.sum_prod_type]
  rw [splitN (M := ℤ)]
  simp only [vwQ, vwBlocks, split3]
  simp [ha, h1, h2, h3, h5, h6, h7, h8, sp, sm, yOf, sub_eq_add_neg, add_assoc]
theorem row_loc (I : FourBlock k n) (x : ZVec k) (z : LocalCol (3 * k) (n + 1) → ℤ)
    (i : Fin (n + 1)) (hi : i.val < n) (a : Fin (3 * k)) (ha : a.val < k) :
    (vwQ I x).blocks.matrix.mulVec z (some i, a) =
      I.localPart.matrix.mulVec (yOf z) (some ⟨i.val, hi⟩, ⟨a.val, ha⟩) +
        sp z (some ⟨i.val, hi⟩, ⟨a.val, ha⟩) - sm z (some ⟨i.val, hi⟩, ⟨a.val, ha⟩) := by
  have h1 : ∀ b : Fin k, (k + b.val = a.val ↔ False) := fun b => by simp; omega
  have h2 : ∀ b : Fin k, (2 * k + b.val = a.val ↔ False) := fun b => by simp; omega
  have h3 : ∀ b : Fin k, (2 * k + b.val = k + a.val ↔ False) := fun b => by simp; omega
  have h4 : ∀ b : Fin k, (k + b.val = k + a.val ↔ b = ⟨a.val, ha⟩) := fun b => by
    simp [Fin.ext_iff]
  have h4' : ∀ b : Fin k, (2 * k + b.val = 2 * k + a.val ↔ b = ⟨a.val, ha⟩) := fun b => by
    simp [Fin.ext_iff]
  have h6 : ∀ b : Fin k, (b.val = k + a.val ↔ False) := fun b => by simp; omega
  have h6' : ∀ b : Fin k, (b.val = 2 * k + a.val ↔ False) := fun b => by simp; omega
  have h6'' : ∀ b : Fin k, (k + b.val = 2 * k + a.val ↔ False) := fun b => by simp; omega
  have h7 : ∀ b : Fin k, ¬ (2 * k + b.val < k) := fun b => by omega
  have h8 : ∀ b : Fin k, ¬ (k + b.val < k) := fun b => by omega
  have hiq : ∀ j : Fin n, ((i = ⟨j.val, by omega⟩) ↔ (⟨i.val, hi⟩ : Fin n) = j) := fun j => by
    simp [Fin.ext_iff, eq_comm]
  simp only [Matrix.mulVec, dotProduct, NFold.matrix, Fintype.sum_prod_type, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  simp only [vwQ, vwBlocks, split3]
  have h5 : ∀ b : Fin k, (b.val = a.val ↔ b = ⟨a.val, ha⟩) := fun b => by simp [Fin.ext_iff]
  simp [hi, ha, h1, h2, h3, h4, h4', h5, h6, h6', h6'', h7, h8, sp, sm, yOf, sub_eq_add_neg,
    add_assoc, hiq]
theorem row_zero_a (I : FourBlock k n) (x : ZVec k) (z : LocalCol (3 * k) (n + 1) → ℤ)
    (r : Option (Fin (n + 1))) (a : Fin (3 * k)) (ha : ¬ a.val < k) :
    (vwQ I x).blocks.matrix.mulVec z (r, a) = 0 ∧ (vwQ I x).b (r, a) = 0 := by
  refine ⟨?_, by simp [vwQ, ha]⟩
  simp only [Matrix.mulVec, dotProduct, NFold.matrix]
  apply Finset.sum_eq_zero
  intro j _
  cases r <;> simp [vwQ, vwBlocks, ha]
theorem row_zero_n (I : FourBlock k n) (x : ZVec k) (z : LocalCol (3 * k) (n + 1) → ℤ)
    (i : Fin (n + 1)) (hi : ¬ i.val < n) (a : Fin (3 * k)) :
    (vwQ I x).blocks.matrix.mulVec z (some i, a) = 0 ∧ (vwQ I x).b (some i, a) = 0 := by
  refine ⟨?_, by simp [vwQ, hi]⟩
  simp only [Matrix.mulVec, dotProduct, NFold.matrix]
  apply Finset.sum_eq_zero
  intro j _
  simp [vwQ, vwBlocks, hi]
theorem obj_eq (I : FourBlock k n) (x : ZVec k) (z : LocalCol (3 * k) (n + 1) → ℤ) :
    Objective (vwQ I x).program z =
      ∑ j : LocalCol k n, I.c (some j.1, j.2) * yOf z j +
        penaltyCoefficient I * ∑ r : BlockRow k n, (sp z r + sm z r) := by
  have h7 : ∀ b : Fin k, ¬ (2 * k + b.val < k) := fun b => by omega
  have h8 : ∀ b : Fin k, ¬ (k + b.val < k) := fun b => by omega
  have h9 : ∀ b : Fin k, ¬ (2 * k + b.val < 2 * k) := fun b => by omega
  have h10 : ∀ b : Fin k, (k + b.val < 2 * k) := fun b => by omega
  have h11 : ∀ b : Fin k, (b.val < 2 * k) := fun b => by omega
  simp only [Objective, BoundedNFold.program, Fintype.sum_prod_type]
  rw [splitN (M := ℤ)]
  simp only [vwQ, split3]
  simp [h7, h8, h9, h10, h11, sp, sm, yOf, Fintype.sum_option, Finset.sum_add_distrib,
    Finset.mul_sum, mul_add]
  ring
theorem inb_iff {V : Type} (l u : V → ℤ) (z : V → ℤ) :
    InBounds (fun j => some (l j)) (fun j => some (u j)) z ↔ ∀ j, l j ≤ z j ∧ z j ≤ u j := by
  constructor
  · rintro ⟨h1, h2⟩ j
    exact ⟨h1 j _ rfl, h2 j _ rfl⟩
  · intro h
    refine ⟨fun j a ha => ?_, fun j a ha => ?_⟩
    · cases ha; exact (h j).1
    · cases ha; exact (h j).2
theorem eq_rows (I : FourBlock k n) (x : ZVec k) (z : LocalCol (3 * k) (n + 1) → ℤ)
    (hz : (vwQ I x).blocks.matrix.mulVec z = (vwQ I x).b) (r : BlockRow k n) :
    sp z r - sm z r = residual I x (yOf z) r := by
  obtain ⟨r1, a⟩ := r
  cases r1 with
  | none =>
    have h := congrFun hz (none, ⟨a.val, by omega⟩)
    rw [row_glob I x z _ a.isLt] at h
    simp only [vwQ, a.isLt, dite_true] at h
    simp only [Main.residual, rhsF, Fin.eta] at h ⊢
    simp only [Pi.sub_apply] at h ⊢
    linarith
  | some i =>
    have h := congrFun hz (some ⟨i.val, by omega⟩, ⟨a.val, by omega⟩)
    rw [row_loc I x z _ i.isLt _ a.isLt] at h
    simp only [vwQ, a.isLt, i.isLt, dite_true] at h
    simp only [Main.residual, rhsF, Fin.eta] at h ⊢
    simp only [Pi.sub_apply] at h ⊢
    linarith
theorem feas_props (I : FourBlock k n) (x : ZVec k) (z : LocalCol (3 * k) (n + 1) → ℤ)
    (hz : Feasible (vwQ I x).program z) :
    LocalBox I (yOf z) ∧ (∀ r, 0 ≤ sp z r ∧ 0 ≤ sm z r) ∧
      (∀ r, sp z r - sm z r = residual I x (yOf z) r) := by
  obtain ⟨heq, hb⟩ := hz
  have hb' := (inb_iff _ _ z).1 hb
  refine ⟨fun j => ?_, fun r => ?_, eq_rows I x z heq⟩
  · have h := hb' (⟨j.1.val, by omega⟩, ⟨j.2.val, by have := j.2.isLt; omega⟩)
    simp only [vwQ, j.1.isLt, j.2.isLt, dite_true, Fin.eta] at h
    exact h
  · obtain ⟨r1, a⟩ := r
    have h8 : ¬ (k + a.val < k) := by omega
    have h9 : ¬ (2 * k + a.val < k) := by omega
    cases r1 with
    | none =>
      have h1 := (hb' (⟨n, by omega⟩, ⟨a.val, by have := a.isLt; omega⟩)).1
      have h2 := (hb' (⟨n, by omega⟩, ⟨k + a.val, by have := a.isLt; omega⟩)).1
      simp only [vwQ, lt_irrefl, dite_false] at h1 h2
      exact ⟨h1, h2⟩
    | some i =>
      have h1 := (hb' (⟨i.val, by omega⟩, ⟨k + a.val, by have := a.isLt; omega⟩)).1
      have h2 := (hb' (⟨i.val, by omega⟩, ⟨2 * k + a.val, by have := a.isLt; omega⟩)).1
      simp only [vwQ, i.isLt, h8, h9, dite_true, dite_false] at h1 h2
      exact ⟨h1, h2⟩
theorem K_nonneg (I : FourBlock k n) (hI : GoodBox I) : 0 ≤ penaltyCoefficient I := by
  have : 0 ≤ variation I := Finset.sum_nonneg fun j _ =>
    mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hI.2 j))
  unfold penaltyCoefficient; linarith
theorem res_le_slack (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ) (hy : LocalBox I y)
    (r : BlockRow k n) : |Main.residual I x y r| ≤ slackF I x r := by
  have hres : Main.residual I x y r =
      (rhsF I x r - ∑ j : LocalCol k n, I.localPart.matrix r j * lo I (some j.1, j.2)) -
        ∑ j : LocalCol k n, I.localPart.matrix r j * (y j - lo I (some j.1, j.2)) := by
    simp only [Main.residual, rhsF, Pi.sub_apply, Matrix.mulVec, dotProduct, mul_sub,
      Finset.sum_sub_distrib]
    ring
  rw [hres]
  unfold slackF
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  have h1 := hy j
  have h2 : |y j - lo I (some j.1, j.2)| ≤ hi I (some j.1, j.2) - lo I (some j.1, j.2) := by
    rw [abs_of_nonneg (by linarith)]; linarith
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
theorem maxpm (t : ℤ) : max t 0 + max (-t) 0 = |t| := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
theorem pen_eq (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ) :
    penalized I x y = c0x I x + ∑ j : LocalCol k n, I.c (some j.1, j.2) * y j +
      penaltyCoefficient I * ∑ r, |Main.residual I x y r| := by
  simp only [penalized, Objective, FourBlock.program, c0x, Fintype.sum_prod_type,
    Fintype.sum_option, joinPoint]
def ext (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ) :
    LocalCol (3 * k) (n + 1) → ℤ := fun j =>
  if h : j.1.val < n then
    (if hb : j.2.val < k then y (⟨j.1.val, h⟩, ⟨j.2.val, hb⟩)
     else if hb2 : j.2.val < 2 * k then
       max (Main.residual I x y (some ⟨j.1.val, h⟩, ⟨j.2.val - k, by omega⟩)) 0
     else max (-(Main.residual I x y (some ⟨j.1.val, h⟩,
       ⟨j.2.val - 2 * k, by have := j.2.isLt; omega⟩))) 0)
  else
    (if hb : j.2.val < k then max (Main.residual I x y (none, ⟨j.2.val, hb⟩)) 0
     else if hb2 : j.2.val < 2 * k then
       max (-(Main.residual I x y (none, ⟨j.2.val - k, by omega⟩))) 0
     else 0)
theorem yOf_ext (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ) :
    yOf (ext I x y) = y := by
  funext j
  simp [yOf, ext, j.1.isLt, j.2.isLt]
theorem sp_ext (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ) (r : BlockRow k n) :
    sp (ext I x y) r = max (Main.residual I x y r) 0 := by
  obtain ⟨r1, a⟩ := r
  have h8 : ¬ (k + a.val < k) := by omega
  have h9 : k + a.val < 2 * k := by omega
  cases r1 with
  | none => simp [sp, ext, a.isLt]
  | some i => simp [sp, ext, i.isLt, h8, h9]
theorem sm_ext (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ) (r : BlockRow k n) :
    sm (ext I x y) r = max (-(Main.residual I x y r)) 0 := by
  obtain ⟨r1, a⟩ := r
  have h8 : ¬ (k + a.val < k) := by omega
  have h9 : k + a.val < 2 * k := by omega
  have h10 : ¬ (2 * k + a.val < k) := by omega
  have h11 : ¬ (2 * k + a.val < 2 * k) := by omega
  cases r1 with
  | none => simp [sm, ext, h8, h9]
  | some i => simp [sm, ext, i.isLt, h10, h11]
theorem bnd_pos (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ) (hy : LocalBox I y)
    (o : Option (Fin n)) (a a' : Fin k) (h : a.val = a'.val) :
    0 ≤ max (Main.residual I x y (o, a)) 0 ∧ max (Main.residual I x y (o, a)) 0 ≤ slackF I x (o, a') := by
  have e : a = a' := Fin.ext h
  subst e
  have := res_le_slack I x y hy (o, a)
  refine ⟨le_max_right _ _, max_le ((le_abs_self _).trans this) ((abs_nonneg _).trans this)⟩
theorem bnd_neg (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ) (hy : LocalBox I y)
    (o : Option (Fin n)) (a a' : Fin k) (h : a.val = a'.val) :
    0 ≤ max (-Main.residual I x y (o, a)) 0 ∧
      max (-Main.residual I x y (o, a)) 0 ≤ slackF I x (o, a') := by
  have e : a = a' := Fin.ext h
  subst e
  have := res_le_slack I x y hy (o, a)
  refine ⟨le_max_right _ _, max_le ((neg_le_abs _).trans this) ((abs_nonneg _).trans this)⟩
theorem mod1 (m : ℕ) (h1 : k ≤ m) (h2 : m < 2 * k) : m % k = m - k := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
theorem mod2 (m : ℕ) (h1 : 2 * k ≤ m) (h2 : m < 3 * k) : m % k = m - 2 * k := by
  rw [Nat.mod_eq_sub_mod (by omega : k ≤ m), Nat.mod_eq_sub_mod (by omega : k ≤ m - k),
    Nat.mod_eq_of_lt (by omega)]
  omega
theorem ext_feasible (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ) (hy : LocalBox I y)
    (hI : GoodBox I) : Feasible (vwQ I x).program (ext I x y) := by
  refine ⟨?_, (inb_iff _ _ _).2 ?_⟩
  · change (vwQ I x).blocks.matrix.mulVec (ext I x y) = (vwQ I x).b
    funext r
    obtain ⟨r1, a⟩ := r
    by_cases ha : a.val < k
    · have key : ∀ rr : BlockRow k n,
          I.localPart.matrix.mulVec (yOf (ext I x y)) rr + sp (ext I x y) rr - sm (ext I x y) rr =
            rhsF I x rr := by
        intro rr
        rw [yOf_ext, sp_ext, sm_ext]
        have := maxpm (Main.residual I x y rr)
        have e1 : max (Main.residual I x y rr) 0 - max (-Main.residual I x y rr) 0 =
            Main.residual I x y rr := by
          rcases le_total 0 (Main.residual I x y rr) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        simp only [Main.residual, rhsF, Pi.sub_apply] at e1 ⊢
        linarith
      cases r1 with
      | none =>
        rw [row_glob I x _ a ha, key]
        simp [vwQ, ha]
      | some i =>
        by_cases hi : i.val < n
        · rw [row_loc I x _ i hi a ha, key]
          simp [vwQ, ha, hi]
        · rw [(row_zero_n I x (ext I x y) i hi a).1, (row_zero_n I x (ext I x y) i hi a).2]
    · rw [(row_zero_a I x (ext I x y) r1 a ha).1, (row_zero_a I x (ext I x y) r1 a ha).2]
  · rintro ⟨⟨i, hi⟩, ⟨b, hb⟩⟩
    by_cases h1 : i < n
    · by_cases h2 : b < k
      · have := hy (⟨i, h1⟩, ⟨b, h2⟩)
        simp only [vwQ, ext, h1, h2, dite_true]
        exact this
      · by_cases h3 : b < 2 * k
        · simp only [vwQ, ext, h1, h2, h3, dite_true, dite_false]
          exact bnd_pos I x y hy _ _ _ (by simp; rw [mod1 b (by omega) h3])
        · simp only [vwQ, ext, h1, h2, h3, dite_true, dite_false]
          exact bnd_neg I x y hy _ _ _ (by simp; rw [mod2 b (by omega) hb])
    · by_cases h2 : b < k
      · have h3 : b < 2 * k := by omega
        simp only [vwQ, ext, h1, h2, h3, dite_true, dite_false]
        exact bnd_pos I x y hy _ _ _ (by simp; rw [Nat.mod_eq_of_lt h2])
      · by_cases h3 : b < 2 * k
        · simp only [vwQ, ext, h1, h2, h3, dite_true, dite_false]
          exact bnd_neg I x y hy _ _ _ (by simp; rw [mod1 b (by omega) h3])
        · simp only [vwQ, ext, h1, h2, h3, dite_true, dite_false]
          exact ⟨le_rfl, le_rfl⟩
theorem obj_ext (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ) :
    c0x I x + Objective (vwQ I x).program (ext I x y) = penalized I x y := by
  rw [obj_eq, pen_eq, yOf_ext]
  simp only [sp_ext, sm_ext, maxpm]
  ring
theorem obj_lower (I : FourBlock k n) (x : ZVec k) (hI : GoodBox I)
    (z : LocalCol (3 * k) (n + 1) → ℤ) (hz : Feasible (vwQ I x).program z) :
    penalized I x (yOf z) ≤ c0x I x + Objective (vwQ I x).program z := by
  obtain ⟨_, hpos, hres⟩ := feas_props I x z hz
  rw [obj_eq, pen_eq]
  have hK := K_nonneg I hI
  have : ∑ r, |Main.residual I x (yOf z) r| ≤ ∑ r : BlockRow k n, (sp z r + sm z r) :=
    Finset.sum_le_sum fun r _ => by
      rw [← hres r]
      have := hpos r
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have := mul_le_mul_of_nonneg_left this hK
  linarith
theorem vw_feasible' {k n : ℕ} (I : FourBlock k n) (x : ZVec k) (hI : GoodBox I) :
    ∃ z, Feasible (vwQ I x).program z :=
  ⟨ext I x (fun j => lo I (some j.1, j.2)),
    ext_feasible I x _ (fun j => ⟨le_rfl, hI.2 _⟩) hI⟩
theorem vw_optimal' {k n : ℕ} (I : FourBlock k n) (x : ZVec k) (hI : GoodBox I)
    (z : LocalCol (3 * k) (n + 1) → ℤ) (hz : Optimal (vwQ I x).program z) :
    Attains I x (yOf z) ∧
      F I x = (((c0x I x + Objective (vwQ I x).program z : ℤ) : ℝ) : EReal) := by
  obtain ⟨hzf, hmin⟩ := hz
  have hbox := (feas_props I x z hzf).1
  have hlow := obj_lower I x hI z hzf
  have hle : ∀ y', LocalBox I y' → c0x I x + Objective (vwQ I x).program z ≤ penalized I x y' :=
    fun y' hy' => by
      have := hmin _ (ext_feasible I x y' hy' hI)
      rw [← obj_ext I x y']; linarith
  have heq : c0x I x + Objective (vwQ I x).program z = penalized I x (yOf z) :=
    le_antisymm (hle _ hbox) hlow
  have hF : F I x = ((penalized I x (yOf z) : ℝ) : EReal) := by
    refine le_antisymm (sInf_le ⟨yOf z, hbox, rfl⟩) (le_sInf ?_)
    rintro _ ⟨y', hy', rfl⟩
    have := hle y' hy'
    rw [heq] at this
    exact EReal.coe_le_coe_iff.mpr (Int.cast_le.mpr this)
  exact ⟨⟨hbox, hF⟩, by rw [hF, heq]⟩
end FourBlockIP350.VW.C
namespace FourBlockIP350.NF
open FourBlockIP350.Main OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
theorem g1_mono {K K' Δ Δ' : ℕ} (hK : K ≤ K') (hΔ : Δ ≤ Δ') : g1 K Δ ≤ g1 K' Δ' := by
  unfold g1
  have h1 : 2 * K * Δ + 1 ≤ 2 * K' * Δ' + 1 := by gcongr
  calc K * (2 * K * Δ + 1) ^ K ≤ K' * (2 * K' * Δ' + 1) ^ K := by gcongr
    _ ≤ K' * (2 * K' * Δ' + 1) ^ K' := by
        gcongr
        omega
theorem graverBound_mono {K K' Δ Δ' : ℕ} (hK : K ≤ K') (hΔ : Δ ≤ Δ') :
    graverBound K Δ ≤ graverBound K' Δ' := by
  unfold graverBound
  have hg := g1_mono hK hΔ
  have h1 : 2 * K * (K * Δ * g1 K Δ) + 1 ≤ 2 * K' * (K' * Δ' * g1 K' Δ') + 1 := by gcongr
  calc (2 * K * (K * Δ * g1 K Δ) + 1) ^ K * g1 K Δ
      ≤ (2 * K' * (K' * Δ' * g1 K' Δ') + 1) ^ K * g1 K' Δ' := by gcongr
    _ ≤ (2 * K' * (K' * Δ' * g1 K' Δ') + 1) ^ K' * g1 K' Δ' := by
        gcongr
        omega
theorem dpNeed_mono {K K' Δ Δ' G G' : ℕ} (hK : K ≤ K') (hΔ : Δ ≤ Δ') (hG : G ≤ G') :
    dpNeed K Δ G ≤ dpNeed K' Δ' G' := by
  unfold dpNeed
  calc (2 * (Δ + 1) * (G + 1) + 1) ^ (K + 2) ≤ (2 * (Δ' + 1) * (G' + 1) + 1) ^ (K + 2) := by
        gcongr
    _ ≤ (2 * (Δ' + 1) * (G' + 1) + 1) ^ (K' + 2) := by
        gcongr
        omega
theorem kap_mono (k : ℕ) {Δ Δ' : ℕ} (h : Δ ≤ Δ') : kap k Δ ≤ kap k Δ' := by
  unfold kap
  apply Nat.size_le_size
  exact dpNeed_mono le_rfl (by omega) (graverBound_mono le_rfl (by omega))
theorem maxEntry_le {K n Δ : ℕ} (Q : NFold K n) (hQ : Q.Bounded Δ) : maxEntry Q ≤ Δ := by
  unfold maxEntry
  apply Finset.sup_le
  intro p _
  obtain ⟨h1, h2⟩ := hQ p.1 p.2.1 p.2.2
  apply max_le
  · zify; simpa using h1
  · zify; simpa using h2
end FourBlockIP350.NF
namespace FourBlockIP350.VW
open FourBlockIP350.Main FourBlockIP350.NF OAI.MetricKMedian.Binary
  OAI.MetricKMedian.Binary.Automatic
abbrev PosFB := {a : Σ p : ℕ × ℕ, FourBlock p.1 p.2 × ZVec p.1 // 0 < a.1.1 ∧ 0 < a.1.2}
theorem vw_glue :
    ∃ P : IntMul.MultitapeTM, ∃ f : ℕ → ℕ → ℕ, ComputablePairFunction f ∧
    ∃ d : ℕ, ∀ k n Δ : ℕ, 0 < k → 0 < n → 0 < Δ →
      ∀ I : FourBlock k n, I.localPart.Bounded Δ → GoodBox I →
      ∀ x : ZVec k, ∃ y : LocalCol k n → ℤ, ∃ v : ℤ,
        Attains I x y ∧ F I x = ((v : ℝ) : EReal) ∧
        ComputesWithin P (encFourBlock I ++ encVector (List.finRange k) x)
          (encInt v ++ encVector (localOrder k n) y)
          (f k Δ * (1 + (encFourBlock I).length +
            (encVector (List.finRange k) x).length)^d) := by
  obtain ⟨bs, hbsP, hbs⟩ := bestStep_exists
  obtain ⟨parse, hparseP, hparse⟩ := parseFB_exists'
  obtain ⟨kf, hkfP, hkf⟩ := kfVW_exists'
  let bd : List Bool × List Unit → ℕ × ℕ × Inst × ℤ := fun w => buildVW (parse w.1)
  have hd : Automatic.Poly bd :=
    Poly.comp (f := buildVW) (g := fun w : List Bool × List Unit => parse w.1) buildVW_poly'
      (Poly.comp (f := parse) (g := Prod.fst) hparseP Poly.fst)
  have hd1 : Automatic.Poly (fun w : List Bool × List Unit => (bd w).1) :=
    Poly.comp (f := Prod.fst) (g := bd) Poly.fst hd
  have hd2 : Automatic.Poly (fun w : List Bool × List Unit => (bd w).2) :=
    Poly.comp (f := Prod.snd) (g := bd) Poly.snd hd
  have hd21 : Automatic.Poly (fun w : List Bool × List Unit => (bd w).2.1) :=
    Poly.comp (f := Prod.fst) (g := fun w => (bd w).2) Poly.fst hd2
  have hd22 : Automatic.Poly (fun w : List Bool × List Unit => (bd w).2.2) :=
    Poly.comp (f := Prod.snd) (g := fun w => (bd w).2) Poly.snd hd2
  have hd221 : Automatic.Poly (fun w : List Bool × List Unit => (bd w).2.2.1) :=
    Poly.comp (f := Prod.fst) (g := fun w => (bd w).2.2) Poly.fst hd22
  have hd222 : Automatic.Poly (fun w : List Bool × List Unit => (bd w).2.2.2) :=
    Poly.comp (f := Prod.snd) (g := fun w => (bd w).2.2) Poly.snd hd22
  have hA : Automatic.Poly
      (fun w : List Bool × List Unit => ((bd w).1, (bd w).2.1, (bd w).2.2.2)) :=
    Poly.pair hd1 (Poly.pair hd21 hd222)
  have hB : Automatic.Poly
      (fun w : List Bool × List Unit => solveL bs (bd w).2.2.1 w.2) :=
    Poly.comp (f := fun x : Inst × List Unit => solveL bs x.1 x.2)
      (g := fun w : List Bool × List Unit => ((bd w).2.2.1, w.2)) (POLY.solve_poly' bs hbsP)
      (Poly.pair hd221 Poly.snd)
  have hfP : Automatic.Poly (fun w : List Bool × List Unit => vwAlgWith parse bs w) :=
    Poly.comp (f := fun p : (ℕ × ℕ × ℤ) × (Bool × List ℤ × ℤ) => outVW p.1.1 p.1.2.1 p.1.2.2 p.2)
      (g := fun w : List Bool × List Unit =>
        (((bd w).1, (bd w).2.1, (bd w).2.2.2), solveL bs (bd w).2.2.1 w.2))
      outVW_poly' (Poly.pair hA hB)
  let ea : PosFB → List Bool := fun a => encFourBlock a.1.2.1 ++ encVector (List.finRange _) a.1.2.2
  let κ : PosFB → ℕ := fun a => kap (3 * a.1.1.1) (max (maxEntry a.1.2.1.localPart) 1)
  obtain ⟨C, P, hP⟩ := Bridge.intmul_fpt_of_poly ea κ
    (fun a => vwAlgWith parse bs (ea a, List.replicate (2 ^ κ a) ())) kf hkfP
    (fun a => hkf a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2.1 a.2.2) _ hfP (fun _ => rfl)
  refine ⟨P, fun k Δ => C * 2 ^ (C * kap (3 * k) (max Δ 1)), fVW_computable' C, C, ?_⟩
  intro k n Δ hk hn _ I hI hGB x
  set M := max (maxEntry I.localPart) 1 with hM
  have hpad : dpNeed (3 * (3 * k)) (maxEntry (vwQ I x).blocks + 1)
      (graverBound (3 * (3 * k)) (maxEntry (vwQ I x).blocks + 1)) ≤
      (List.replicate (2 ^ kap (3 * k) M) ()).length := by
    rw [List.length_replicate]
    have hle := vwQ_maxEntry' I x
    refine le_trans ?_ (Nat.lt_size_self _).le
    exact dpNeed_mono le_rfl (by omega) (graverBound_mono le_rfl (by omega))
  obtain ⟨a, ha, hne, henc⟩ :=
    solve_correct bs hbs (by omega : 0 < 3 * k) (Nat.succ_pos n) (vwQ I x) _ hpad
  obtain ⟨z, v, hz, hv, rfl⟩ : ∃ z v, Optimal (vwQ I x).program z ∧
      v = Objective (vwQ I x).program z ∧ a = Answer.optimum z v := by
    cases a with
    | optimum z v => exact ⟨z, v, ha.1, ha.2, rfl⟩
    | infeasible => exact absurd (FourBlockIP350.VW.C.vw_feasible' I x hGB) ha
    | unbounded => exact absurd rfl hne
  have hr := encAnsL_opt' _ _ z v henc
  obtain ⟨hatt, hF⟩ := FourBlockIP350.VW.C.vw_optimal' I x hGB z hz
  refine ⟨yOf z, c0x I x + v, hatt, by rw [hF, hv], ?_⟩
  have hout : vwAlgWith parse bs (ea ⟨⟨(k, n), I, x⟩, hk, hn⟩,
      List.replicate (2 ^ kap (3 * k) M) ()) =
      encInt (c0x I x + v) ++ encVector (localOrder k n) (yOf z) := by
    show vwAlgWith parse bs (encFourBlock I ++ encVector (List.finRange k) x, _) = _
    unfold vwAlgWith
    simp only [hparse k n I x hk hn, buildVW_spec' I x hk hn, hr, outVW]
    rw [show (List.map z (localOrder (3 * k) (n + 1))) = vecOf z from rfl, yPartL_spec']
    rfl
  obtain ⟨t, ht, hrun⟩ := hP ⟨⟨(k, n), I, x⟩, hk, hn⟩
  refine ⟨t, le_trans ht ?_, ?_⟩
  · show C * 2 ^ (C * kap (3 * k) M) *
        ((encFourBlock I ++ encVector (List.finRange k) x).length + 1) ^ C ≤
      C * 2 ^ (C * kap (3 * k) (max Δ 1)) *
        (1 + (encFourBlock I).length + (encVector (List.finRange k) x).length) ^ C
    rw [List.length_append]
    have hlen : (encFourBlock I).length + (encVector (List.finRange k) x).length + 1 =
        1 + (encFourBlock I).length + (encVector (List.finRange k) x).length := by ring
    rw [hlen]
    gcongr
    · norm_num
    · exact kap_mono _ (max_le_max (maxEntry_le I.localPart hI) le_rfl)
  · rw [← hout]
    exact hrun
end FourBlockIP350.VW

open FourBlockIP350.Main in
theorem solution :
    ∃ P : IntMul.MultitapeTM, ∃ f : ℕ → ℕ → ℕ, ComputablePairFunction f ∧
    ∃ d : ℕ, ∀ k n Δ : ℕ, 0 < k → 0 < n → 0 < Δ →
      ∀ I : FourBlock k n, I.localPart.Bounded Δ → GoodBox I →
      ∀ x : ZVec k, ∃ y : LocalCol k n → ℤ, ∃ v : ℤ,
        Attains I x y ∧ F I x = ((v : ℝ) : EReal) ∧
        ComputesWithin P (encFourBlock I ++ encVector (List.finRange k) x)
          (encInt v ++ encVector (localOrder k n) y)
          (f k Δ * (1 + (encFourBlock I).length +
            (encVector (List.finRange k) x).length)^d) := FourBlockIP350.VW.vw_glue
