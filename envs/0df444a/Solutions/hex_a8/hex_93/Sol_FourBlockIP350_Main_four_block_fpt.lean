-- Prove2me | solution 1 for FourBlockIP350.Main.four_block_fpt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:49:26.191549+00:00
-- url     : https://prove2.me/submissions/64879c51-5672-4c38-96be-ff9d4735692c

import Mathlib
import Definitions.hex_96.hex_e8.Def_FourBlockIP350_MN_Spec
import Definitions.hex_9e.hex_dc.Def_FourBlockIP350_MN_VWProofs
import Theorems.hex_3f.hex_da.Thm_FourBlockIP350_NF_bestStep_exists
import Theorems.hex_c1.hex_a8.Thm_FourBlockIP350_NF_solve_correct
import Theorems.hex_0a.hex_15.Thm_FourBlockIP350_Main_Bridge_computablePair_of_poly
import Definitions.hex_74.hex_74.Def_FourBlockIP350_MN_PB
import Definitions.hex_83.hex_60.Def_FourBlockIP350_MN_PC
import Definitions.hex_dd.hex_95.Def_FourBlockIP350_MN_PD
import Theorems.hex_cf.hex_7e.Thm_FourBlockIP350_CV_convic_poly
import Theorems.hex_f7.hex_ce.Thm_FourBlockIP350_Main_Bridge_intmul_fpt_of_poly
namespace FourBlockIP350.MN.A
open FourBlockIP350.Main FourBlockIP350.NF FourBlockIP350.VW OAI.MetricKMedian.Binary
  OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators
def toFB (p : Data4 × List ℤ) : FBData :=
  (p.1.1, p.1.2.1, p.1.2.2.1.flatMap id, p.1.2.2.2.1, p.1.2.2.2.2.1,
    p.1.2.2.2.2.2.1.map Prod.snd, p.1.2.2.2.2.2.2.map Prod.snd, p.2)
theorem toFB_poly : Poly (fun x : Data4 × List ℤ × List Unit => toFB (x.1, x.2.1)) := by
  unfold toFB; fun_prop
theorem toFB_data4 {k n : ℕ} (I : FourBlock k n) (x : ZVec k) :
    toFB (data4 I, List.ofFn x) = fbData I x := by
  have h1 : ∀ e : Option ℤ, (epOf e).2 = e.getD 0 := by
    intro e; cases e <;> rfl
  simp only [toFB, data4, fbData, List.flatMap_map, List.map_map, List.ofFn_eq_map]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl
    (Prod.ext ?_ (Prod.ext ?_ rfl))))))
  · simp only [id]
  · apply List.map_congr_left; intro j _; simp [h1, lo]
  · apply List.map_congr_left; intro j _; simp [h1, hi]
def outA (p : (ℕ × ℕ × ℤ) × (Bool × List ℤ × ℤ)) : ℤ × List ℤ :=
  (p.1.2.2 + p.2.2.2, yPartL p.1.1 p.1.2.1 p.2.2.1)
theorem outA_poly : Poly outA := by
  unfold outA
  simp only [B.yPartL_eq]
  fun_prop
def vwF (bs : BS) (x : Data4 × List ℤ × List Unit) : ℤ × List ℤ :=
  outA (((buildVW (toFB (x.1, x.2.1))).1, (buildVW (toFB (x.1, x.2.1))).2.1,
      (buildVW (toFB (x.1, x.2.1))).2.2.2),
    solveL bs (buildVW (toFB (x.1, x.2.1))).2.2.1 x.2.2)
theorem vwF_poly (bs : BS) (hbs : Poly bs) : Poly (vwF bs) := by
  let bd : Data4 × List ℤ × List Unit → ℕ × ℕ × Inst × ℤ := fun x => buildVW (toFB (x.1, x.2.1))
  have hd : Poly bd :=
    Poly.comp (f := buildVW) (g := fun x : Data4 × List ℤ × List Unit => toFB (x.1, x.2.1))
      B.buildVW_poly' toFB_poly
  have hd1 : Poly (fun w => (bd w).1) := Poly.comp (f := Prod.fst) (g := bd) Poly.fst hd
  have hd2 : Poly (fun w => (bd w).2) := Poly.comp (f := Prod.snd) (g := bd) Poly.snd hd
  have hd21 : Poly (fun w => (bd w).2.1) :=
    Poly.comp (f := Prod.fst) (g := fun w => (bd w).2) Poly.fst hd2
  have hd22 : Poly (fun w => (bd w).2.2) :=
    Poly.comp (f := Prod.snd) (g := fun w => (bd w).2) Poly.snd hd2
  have hd221 : Poly (fun w => (bd w).2.2.1) :=
    Poly.comp (f := Prod.fst) (g := fun w => (bd w).2.2) Poly.fst hd22
  have hd222 : Poly (fun w => (bd w).2.2.2) :=
    Poly.comp (f := Prod.snd) (g := fun w => (bd w).2.2) Poly.snd hd22
  have hA : Poly (fun w : Data4 × List ℤ × List Unit => ((bd w).1, (bd w).2.1, (bd w).2.2.2)) :=
    Poly.pair hd1 (Poly.pair hd21 hd222)
  have hss : Poly (fun w : Data4 × List ℤ × List Unit => w.2.2) :=
    Poly.comp (f := Prod.snd) (g := Prod.snd) Poly.snd Poly.snd
  have hB : Poly (fun w : Data4 × List ℤ × List Unit => solveL bs (bd w).2.2.1 w.2.2) :=
    Poly.comp (f := fun x : Inst × List Unit => solveL bs x.1 x.2)
      (g := fun w : Data4 × List ℤ × List Unit => ((bd w).2.2.1, w.2.2))
      (POLY.solve_poly' bs hbs) (Poly.pair hd221 hss)
  exact Poly.comp (f := outA)
    (g := fun w : Data4 × List ℤ × List Unit =>
      (((bd w).1, (bd w).2.1, (bd w).2.2.2), solveL bs (bd w).2.2.1 w.2.2))
    outA_poly (Poly.pair hA hB)
theorem vw_exists' : ∃ vw : VW, Poly vw ∧ VWSpec vw := by
  obtain ⟨bs, hbsP, hbs⟩ := FourBlockIP350.NF.bestStep_exists
  refine ⟨vwF bs, vwF_poly bs hbsP, ?_⟩
  intro k n Δ hk hn hΔ I hI hGB x pad hpad
  have hle := B.vwQ_maxEntry' I x
  have hme := maxEntry_le I.localPart hI
  have hpad' : dpNeed (3 * (3 * k)) (maxEntry (vwQ I x).blocks + 1)
      (graverBound (3 * (3 * k)) (maxEntry (vwQ I x).blocks + 1)) ≤ pad.length := by
    refine le_trans ?_ hpad
    unfold vwNeed
    exact dpNeed_mono (by omega) (by omega) (graverBound_mono (by omega) (by omega))
  obtain ⟨a, ha, hne, henc⟩ :=
    FourBlockIP350.NF.solve_correct bs hbs (by omega : 0 < 3 * k) (Nat.succ_pos n) (vwQ I x) pad hpad'
  obtain ⟨z, v, hz, hv, rfl⟩ : ∃ z v, Optimal (vwQ I x).program z ∧
      v = Objective (vwQ I x).program z ∧ a = Answer.optimum z v := by
    cases a with
    | optimum z v => exact ⟨z, v, ha.1, ha.2, rfl⟩
    | infeasible => exact absurd (C.vw_feasible' I x hGB) ha
    | unbounded => exact absurd rfl hne
  have hr := B.encAnsL_opt' _ _ z v henc
  obtain ⟨hatt, hF⟩ := C.vw_optimal' I x hGB z hz
  refine ⟨yOf z, c0x I x + v, hatt, by rw [hF, hv], ?_⟩
  unfold vwF
  simp only [toFB_data4, B.buildVW_spec' I x hk hn, hr, outA]
  rw [show (List.map z (localOrder (3 * k) (n + 1))) = vecOf z from rfl, B.yPartL_spec']
  rfl
end FourBlockIP350.MN.A
namespace FourBlockIP350.MN.A
open FourBlockIP350.Main FourBlockIP350.NF FourBlockIP350.VW OAI.MetricKMedian.Binary
  OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators
attribute [local irreducible] kapM convNeed
def stepF (st : List Bool × List Bool) : List Bool × List Bool :=
  ((VW.A.rdE st.1).2, st.2 ++ [st.1.head?.getD false])
theorem stepF_poly : Poly stepF := by
  unfold stepF
  have h1 : Poly (fun st : List Bool × List Bool => VW.A.rdE st.1) := Poly.comp VW.A.rdE_poly Poly.fst
  have h2 : Poly (fun st : List Bool × List Bool => [st.1.head?.getD false]) :=
    Poly.comp (f := fun x : Bool × List Bool => x.1 :: x.2) Poly.list_cons
      (Poly.pair (Poly.comp (f := fun xs : List Bool => xs.head?.getD false) (Poly.list_head false)
        Poly.fst) (Automatic.Poly.const []))
  exact Poly.pair (Poly.comp (f := fun y : ℤ × List Bool => y.2) Poly.snd h1)
    (Poly.comp (f := fun x : List Bool × List Bool => x.1 ++ x.2) Poly.list_append
      (Poly.pair Poly.snd h2))
theorem stepF_grow (st : List Bool × List Bool) :
    (enc (stepF st)).length ≤ (enc st).length + 7 := by
  show (encodePair enc enc (stepF st)).length ≤ (encodePair enc enc st).length + 7
  rw [encodePair_length, encodePair_length]
  unfold stepF
  simp only
  rw [PARSE.encBools_length, PARSE.encBools_length, PARSE.encBools_length,
    PARSE.encBools_length, List.length_append]
  have := VW.A.rdE_len st.1
  simp only [List.length_singleton]
  omega
def rdLF (x : List Bool × List Bool) : List Bool :=
  (((List.range x.1.length).filter (fun i => decide (i < (PARSE.rd x.2).1))).foldl
    (fun st _ => stepF st) ((PARSE.rd x.2).2, ([] : List Bool))).2
theorem rdLF_fold_poly : Poly (fun x : List Bool × List Bool =>
    ((List.range x.1.length).filter (fun i => decide (i < (PARSE.rd x.2).1))).foldl
      (fun st _ => stepF st) ((PARSE.rd x.2).2, ([] : List Bool))) := by
  apply FptBridge.poly_foldl_grow
    (op := fun (_ : List Bool × List Bool) (st : List Bool × List Bool) (_ : ℕ) => stepF st)
    (xs := fun x => (List.range x.1.length).filter (fun i => decide (i < (PARSE.rd x.2).1)))
    (g0 := fun x => ((PARSE.rd x.2).2, ([] : List Bool)))
  · exact Poly.comp stepF_poly (Poly.comp Poly.fst Poly.snd)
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
    show (enc (stepF g)).length ≤ (enc g).length + 0 * _ + (Polynomial.C 7).eval (enc a).length
    rw [Polynomial.eval_C, zero_mul, add_zero]
    exact stepF_grow g
theorem rdLF_poly : Poly rdLF := by
  unfold rdLF
  exact Poly.comp Poly.snd rdLF_fold_poly
theorem fold_stepF : ∀ (ys : List (Option ℤ)) (l : List ℕ) (rest : List Bool) (acc : List Bool),
    l.length = ys.length →
    l.foldl (fun st _ => stepF st) (ys.flatMap encEndpoint ++ rest, acc) =
      (rest, acc ++ ys.map Option.isSome)
  | [], [], rest, acc, _ => by simp
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: ys, _ :: l, rest, acc, h => by
    rw [List.foldl_cons]
    have hs : stepF ((y :: ys).flatMap encEndpoint ++ rest, acc) =
        (ys.flatMap encEndpoint ++ rest, acc ++ [y.isSome]) := by
      unfold stepF
      rw [List.flatMap_cons, List.append_assoc, VW.A.rdE_enc]
      cases y <;> rfl
    rw [hs, fold_stepF ys l rest (acc ++ [y.isSome]) (by simpa using h)]
    simp
theorem rdLF_enc (w : List Bool) (xs : List (Option ℤ)) (rest : List Bool)
    (h : xs.length ≤ w.length) :
    rdLF (w, encList encEndpoint xs ++ rest) = xs.map Option.isSome := by
  unfold rdLF encList
  simp only
  rw [List.append_assoc, PARSE.rd_encNat, PARSE.filter_range_lt h,
    fold_stepF xs _ rest [] (by simp)]
  simp
theorem zip_ep (l : List (Option ℤ)) :
    (l.map Option.isSome).zip (l.map fun e => e.getD 0) = l.map epOf := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, ih]
    cases a <;> rfl
def rowsOf (b flat : List ℤ) : List (List ℤ) :=
  (List.range b.length).map fun i => (flat.drop (i * b.length)).take b.length
theorem rowsOf_poly : Poly (fun p : List ℤ × List ℤ => rowsOf p.1 p.2) := by
  unfold rowsOf; fun_prop
theorem chunk {α β : Type} (f : α → List β) (N : ℕ) (hf : ∀ a, (f a).length = N) :
    ∀ l : List α, (List.range l.length).map (fun i => ((l.flatMap f).drop (i * N)).take N) =
      l.map f
  | [] => rfl
  | a :: t => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons,
      List.flatMap_cons]
    congr 1
    · simp only [zero_mul, List.drop_zero]
      rw [List.take_append_of_le_length (by rw [hf]), List.take_of_length_le (by rw [hf])]
    · rw [← chunk f N hf t]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp]
      rw [show (i + 1) * N = (f a).length + i * N by rw [hf]; ring, List.drop_length_add_append]
def parse4 (w : List Bool) : Data4 :=
  ((PARSE.rd w).1, (PARSE.rd (PARSE.rd w).2).1,
    rowsOf (PARSE.rdL (w, PARSE.s1 w)).1 (PARSE.rdL (w, PARSE.s0 w)).1,
    (PARSE.rdL (w, PARSE.s1 w)).1, (PARSE.rdL (w, PARSE.s2 w)).1,
    (rdLF (w, PARSE.s3 w)).zip (VW.A.rdLE (w, PARSE.s3 w)).1,
    (rdLF (w, VW.A.t4 w)).zip (VW.A.rdLE (w, VW.A.t4 w)).1)
theorem rdLFw_poly {s : List Bool → List Bool} (hs : Poly s) :
    Poly (fun w => rdLF (w, s w)) := Poly.comp rdLF_poly (Poly.pair Poly.identity hs)
theorem zipw_poly {s : List Bool → List Bool} (hs : Poly s) :
    Poly (fun w => (rdLF (w, s w)).zip (VW.A.rdLE (w, s w)).1) :=
  Poly.comp (f := fun x : List Bool × List ℤ => x.1.zip x.2) Poly.list_zip
    (Poly.pair (rdLFw_poly hs) (VW.A.rdLEw1_poly hs))
theorem parse4_poly : Poly parse4 := by
  unfold parse4
  have hrows : Poly (fun w => rowsOf (PARSE.rdL (w, PARSE.s1 w)).1 (PARSE.rdL (w, PARSE.s0 w)).1) :=
    Poly.comp (f := fun p : List ℤ × List ℤ => rowsOf p.1 p.2) rowsOf_poly
      (Poly.pair (PARSE.rdLw1_poly PARSE.s1_poly) (PARSE.rdLw1_poly PARSE.s0_poly))
  exact Poly.pair PARSE.rd1_poly (Poly.pair (Poly.comp (f := fun w : List Bool => (PARSE.rd w).1)
    (g := fun w : List Bool => (PARSE.rd w).2) PARSE.rd1_poly PARSE.rd2_poly)
    (Poly.pair hrows (Poly.pair (PARSE.rdLw1_poly PARSE.s1_poly)
      (Poly.pair (PARSE.rdLw1_poly PARSE.s2_poly) (Poly.pair (zipw_poly PARSE.s3_poly)
        (zipw_poly VW.A.t4_poly))))))
theorem parse4_enc {k n : ℕ} (I : FourBlock k n) : parse4 (encFourBlock I) = data4 I := by
  set w := encFourBlock I with hw
  set E1 := encList encInt ((blockOrder k n).flatMap fun r =>
    (blockOrder k n).map fun j => I.program.matrix r j) with hE1
  set E2 := encList encInt ((blockOrder k n).map I.b) with hE2
  set E3 := encList encInt ((blockOrder k n).map I.c) with hE3
  set E4 := encList encEndpoint ((blockOrder k n).map I.lower) with hE4
  set E5 := encList encEndpoint ((blockOrder k n).map I.upper) with hE5
  have hw' : w = encNat k ++ (encNat n ++ (E1 ++ (E2 ++ (E3 ++ (E4 ++ E5))))) := by
    rw [hw, hE1, hE2, hE3, hE4, hE5]; unfold encFourBlock encVector; simp only [List.append_assoc]
  have hlen : E1.length + E2.length + E3.length + E4.length + E5.length ≤ w.length := by
    rw [hw']; simp only [List.length_append]; omega
  have l1 := PARSE.le_encList ((blockOrder k n).flatMap fun r =>
    (blockOrder k n).map fun j => I.program.matrix r j)
  have l2 := PARSE.le_encList ((blockOrder k n).map I.b)
  have l3 := PARSE.le_encList ((blockOrder k n).map I.c)
  have l4 := VW.A.le_encListE ((blockOrder k n).map I.lower)
  have l5 := VW.A.le_encListE ((blockOrder k n).map I.upper)
  rw [← hE1] at l1; rw [← hE2] at l2; rw [← hE3] at l3; rw [← hE4] at l4; rw [← hE5] at l5
  have r1 : PARSE.rd w = (k, encNat n ++ (E1 ++ (E2 ++ (E3 ++ (E4 ++ E5))))) := by
    rw [hw', PARSE.rd_encNat]
  have r2 : PARSE.rd (encNat n ++ (E1 ++ (E2 ++ (E3 ++ (E4 ++ E5))))) =
      (n, E1 ++ (E2 ++ (E3 ++ (E4 ++ E5)))) := PARSE.rd_encNat _ _
  have h0 : PARSE.s0 w = E1 ++ (E2 ++ (E3 ++ (E4 ++ E5))) := by
    unfold PARSE.s0; rw [r1, r2]
  have q1 : PARSE.rdL (w, PARSE.s0 w) = ((blockOrder k n).flatMap fun r =>
      (blockOrder k n).map fun j => I.program.matrix r j, E2 ++ (E3 ++ (E4 ++ E5))) := by
    rw [h0]; exact PARSE.rdL_enc _ _ _ (by omega)
  have h1 : PARSE.s1 w = E2 ++ (E3 ++ (E4 ++ E5)) := by unfold PARSE.s1; rw [q1]
  have q2 : PARSE.rdL (w, PARSE.s1 w) = ((blockOrder k n).map I.b, E3 ++ (E4 ++ E5)) := by
    rw [h1]; exact PARSE.rdL_enc _ _ _ (by omega)
  have h2 : PARSE.s2 w = E3 ++ (E4 ++ E5) := by unfold PARSE.s2; rw [q2]
  have q3 : PARSE.rdL (w, PARSE.s2 w) = ((blockOrder k n).map I.c, E4 ++ E5) := by
    rw [h2]; exact PARSE.rdL_enc _ _ _ (by omega)
  have h3 : PARSE.s3 w = E4 ++ E5 := by unfold PARSE.s3; rw [q3]
  have q4 : VW.A.rdLE (w, PARSE.s3 w) =
      (((blockOrder k n).map I.lower).map (fun e => e.getD 0), E5) := by
    rw [h3]; exact VW.A.rdLE_enc _ _ _ (by omega)
  have f4 : rdLF (w, PARSE.s3 w) = ((blockOrder k n).map I.lower).map Option.isSome := by
    rw [h3]; exact rdLF_enc _ _ _ (by omega)
  have h4 : VW.A.t4 w = E5 := by unfold VW.A.t4; rw [q4]
  have q5 : VW.A.rdLE (w, VW.A.t4 w) =
      (((blockOrder k n).map I.upper).map (fun e => e.getD 0), []) := by
    rw [h4, ← List.append_nil E5]; exact VW.A.rdLE_enc _ _ _ (by omega)
  have f5 : rdLF (w, VW.A.t4 w) = ((blockOrder k n).map I.upper).map Option.isSome := by
    rw [h4, ← List.append_nil E5]; exact rdLF_enc _ _ _ (by omega)
  unfold parse4
  rw [r1, r2, q1, q2, q3, q4, q5, f4, f5, zip_ep, zip_ep]
  unfold data4 rowsOf
  simp only [List.map_map, List.length_map]
  rw [chunk (fun r => (blockOrder k n).map fun j => I.program.matrix r j) (blockOrder k n).length
    (fun _ => List.length_map _) (blockOrder k n)]
  rfl
def k1L (x : (ℕ × ℕ) × List Unit) : ℕ :=
  PARSE.powL (2 * (4 * x.1.1 + 1) *
    PARSE.powL (2 * (x.1.1 + x.1.1) * x.1.2 + 1, x.1.1 + x.1.1, x.2) + 1, x.1.1, x.2)
def k2L (x : (ℕ × ℕ) × List Unit) : ℕ :=
  PARSE.powL (2 * (4 * x.1.1 + 1) * x.1.2 + 1, x.1.1, x.2)
def ibL (x : (ℕ × ℕ) × List Unit) : ℕ := k1L x * (k1L x + 1) + k2L x * (k2L x + 1) + 1
def kapML (x : (ℕ × ℕ) × List Unit) : ℕ :=
  idpcKap (3 * x.1.1) (x.1.2 + 1) +
    x.1.1 * (Nat.size x.1.1 + ibL ((3 * x.1.1, x.1.2 + 1), x.2)) +
    PARSE.kapL ((3 * x.1.1, x.1.2 + 1), x.2) + 65536 * PARSE.powL (2, 4 * x.1.1, x.2) + 3
section polys
variable {α : Type} [Coding α]
@[fun_prop] theorem size_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => (f x).size) :=
  Poly.comp PARSE.size_poly hf
@[fun_prop] theorem powL_c {f g : α → ℕ} {p : α → List Unit} (hf : Poly f) (hg : Poly g)
    (hp : Poly p) : Poly (fun x => PARSE.powL (f x, g x, p x)) :=
  Poly.comp PARSE.powL_poly (Poly.pair hf (Poly.pair hg hp))
@[fun_prop] theorem kapL_c {f g : α → ℕ} {p : α → List Unit} (hf : Poly f) (hg : Poly g)
    (hp : Poly p) : Poly (fun x => PARSE.kapL ((f x, g x), p x)) :=
  Poly.comp PARSE.kapL_poly (Poly.pair (Poly.pair hf hg) hp)
@[fun_prop] theorem k1L_c {f : α → (ℕ × ℕ) × List Unit} (hf : Poly f) : Poly (fun x => k1L (f x)) := by
  unfold k1L; fun_prop
@[fun_prop] theorem k2L_c {f : α → (ℕ × ℕ) × List Unit} (hf : Poly f) : Poly (fun x => k2L (f x)) := by
  unfold k2L; fun_prop
@[fun_prop] theorem ibL_c {f : α → (ℕ × ℕ) × List Unit} (hf : Poly f) : Poly (fun x => ibL (f x)) := by
  unfold ibL; fun_prop
end polys
theorem kapML_poly : Poly kapML := by
  unfold kapML idpcKap; fun_prop
theorem ibL_eq (K D : ℕ) (p : List Unit) (h : K + K ≤ p.length) :
    ibL ((K, D), p) = idpBits K D := by
  unfold ibL k1L k2L idpBits
  simp only
  rw [PARSE.powL_eq (by omega : K + K ≤ p.length), PARSE.powL_eq (by omega : K ≤ p.length),
    PARSE.powL_eq (by omega : K ≤ p.length)]
theorem kapML_eq (k Δ : ℕ) (p : List Unit) (h : 9 * k + 2 ≤ p.length) :
    kapML ((k, Δ), p) = kapM k Δ := by
  unfold kapML
  simp only
  rw [ibL_eq _ _ _ (by omega), PARSE.kapL_eq _ _ _ (by omega),
    PARSE.powL_eq (by omega : 4 * k ≤ p.length)]
  have e1 : kap (3 * k) (Δ + 1) = Nat.size (vwNeed k (Δ + 1)) := by
    unfold kap vwNeed; rw [show 3 * (3 * k) = 9 * k by ring]
  have e2 : 65536 * 2 ^ (4 * k) = 2 ^ (4 * k + 16) := by rw [pow_add]; norm_num; ring
  rw [e1, e2]
  unfold kapM; rfl
def zerosOf (d : Data4) : List ℤ := (d.2.2.2.1.take d.1).map fun _ => 0
def kfM (w : List Bool) : ℕ :=
  kapML (((parse4 w).1, maxEntryL (VW.A.lInst (toFB (parse4 w, zerosOf (parse4 w))))),
    PARSE.units (VW.A.w3 w))
theorem kfM_poly : Poly kfM := by
  have hp := parse4_poly
  have h1 : Poly (fun w : List Bool => (parse4 w).1) :=
    Poly.comp (f := fun d : Data4 => d.1) Poly.fst hp
  have hz : Poly (fun d : Data4 => zerosOf d) := by unfold zerosOf; fun_prop
  have hT : Poly (fun d : Data4 => toFB (d, zerosOf d)) := by
    unfold toFB; simp only; fun_prop
  have h2 : Poly (fun w : List Bool => maxEntryL (VW.A.lInst (toFB (parse4 w, zerosOf (parse4 w))))) :=
    Poly.comp PARSE.maxEntryL_poly (Poly.comp VW.A.lInst_poly
      (Poly.comp (f := fun d : Data4 => toFB (d, zerosOf d)) hT hp))
  unfold kfM
  exact Poly.comp kapML_poly (Poly.pair (Poly.pair h1 h2)
    (Poly.comp PARSE.units_poly VW.A.w3_poly))
theorem k_le_enc {k n : ℕ} (I : FourBlock k n) : k ≤ (encFourBlock I).length := by
  have := PARSE.le_encList ((blockOrder k n).map I.b)
  simp only [List.length_map, PARSE.blockOrder_length] at this
  unfold encFourBlock encVector
  simp only [List.length_append]
  omega
theorem kfM_enc {k n : ℕ} (I : FourBlock k n) (hk : 0 < k) :
    kfM (encFourBlock I) = kapM k (maxLoc I) := by
  have hz : zerosOf (data4 I) = List.ofFn (fun _ : Fin k => (0 : ℤ)) := by
    unfold zerosOf data4
    simp only [List.ofFn_const, List.map_const', List.length_take, List.length_map,
      PARSE.blockOrder_length]
    congr 1; omega
  unfold kfM
  rw [parse4_enc, hz, toFB_data4, VW.A.maxEntry_fb I _ hk]
  apply kapML_eq
  show 9 * k + 2 ≤ _
  have := k_le_enc I
  simp [PARSE.units, VW.A.w3]; omega
theorem parse_exists' : ∃ parse : List Bool → Data4, Poly parse ∧
    ∀ (k n : ℕ) (I : FourBlock k n), 0 < k → 0 < n → parse (encFourBlock I) = data4 I :=
  ⟨parse4, parse4_poly, fun _ _ I _ _ => parse4_enc I⟩
theorem kf_exists' : ∃ kf : List Bool → ℕ, Poly kf ∧
    ∀ (k n : ℕ) (I : FourBlock k n), 0 < k → 0 < n →
      kf (encFourBlock I) = kapM k (maxLoc I) :=
  ⟨kfM, kfM_poly, fun _ _ I hk _ => kfM_enc I hk⟩
end FourBlockIP350.MN.A
namespace FourBlockIP350.MN.A
open FourBlockIP350.Main FourBlockIP350.NF FourBlockIP350.VW OAI.MetricKMedian.Binary
  OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators
attribute [local irreducible] kapM convNeed
theorem p2 (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le
theorem bm {a b p q : ℕ} (ha : a ≤ 2 ^ p) (hb : b ≤ 2 ^ q) : a * b ≤ 2 ^ (p + q) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb
theorem ba {a b p q : ℕ} (ha : a ≤ 2 ^ p) (hb : b ≤ 2 ^ q) : a + b ≤ 2 ^ (p + q + 1) := by
  have h1 : 2 ^ p ≤ 2 ^ (p + q) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ q ≤ 2 ^ (p + q) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]; omega
theorem bp {a p : ℕ} (K : ℕ) (ha : a ≤ 2 ^ p) : a ^ K ≤ 2 ^ (p * K) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left ha K
theorem one_le : (1 : ℕ) ≤ 2 ^ 0 := le_rfl
theorem idpLcm_le (K : ℕ) : idpLcm K ≤ K ^ K := by
  have hd : idpLcm K ∣ K.factorial := by
    unfold idpLcm
    apply Finset.lcm_dvd
    intro b hb
    rw [Finset.mem_Icc] at hb
    show b ∣ _
    exact Nat.dvd_factorial (by omega) hb.2
  exact le_trans (Nat.le_of_dvd (Nat.factorial_pos K) hd) (Nat.factorial_le_pow K)
theorem mulLcm_le (K : ℕ) : K * idpLcm K ≤ 2 ^ (K * (K + 1)) := by
  calc K * idpLcm K ≤ K * K ^ K := Nat.mul_le_mul le_rfl (idpLcm_le K)
    _ = K ^ (K + 1) := by ring
    _ ≤ (2 ^ K) ^ (K + 1) := Nat.pow_le_pow_left (p2 K) _
    _ = 2 ^ (K * (K + 1)) := by rw [← pow_mul]
theorem idpPeriod_lt (K D : ℕ) : idpPeriod K D < 2 ^ idpBits K D := by
  unfold idpPeriod idpBits
  simp only
  generalize (2 * (4 * K + 1) * (2 * (K + K) * D + 1) ^ (K + K) + 1) ^ K = K1
  generalize (2 * (4 * K + 1) * D + 1) ^ K = K2
  have h1 := mulLcm_le K1
  have h2 := mulLcm_le K2
  calc K1 * idpLcm K1 * (K2 * idpLcm K2 * 1) ≤ 2 ^ (K1 * (K1 + 1)) * 2 ^ (K2 * (K2 + 1)) := by
        rw [mul_one]; exact Nat.mul_le_mul h1 h2
    _ = 2 ^ (K1 * (K1 + 1) + K2 * (K2 + 1)) := by rw [← pow_add]
    _ < 2 ^ (K1 * (K1 + 1) + K2 * (K2 + 1) + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
theorem sum4 {A B S Q x y : ℕ} (hx : x ≤ 2 ^ B) (hy : y ≤ 2 ^ S) :
    2 ^ A + x + y + 2 ^ Q ≤ 2 ^ (A + B + S + Q + 3) := by
  have hT : ∀ e, e ≤ A + B + S + Q → 2 ^ e ≤ 2 ^ (A + B + S + Q) :=
    fun e he => Nat.pow_le_pow_right (by norm_num) he
  have := hT A (by omega); have := hT B (by omega); have := hT S (by omega)
  have := hT Q (by omega)
  have h8 : 2 ^ (A + B + S + Q + 3) = 2 ^ (A + B + S + Q) * 8 := by rw [pow_add]; norm_num
  rw [h8]; omega
theorem kap_ok' (k Δ : ℕ) : fbNeed k (Δ + 1) ≤ 2 ^ kapM k Δ := by
  have hk : kapM k Δ = idpcKap (3 * k) (Δ + 1) + k * (Nat.size k + idpBits (3 * k) (Δ + 1)) +
      Nat.size (vwNeed k (Δ + 1)) + 2 ^ (4 * k + 16) + 3 := by unfold kapM; rfl
  have t2 : (k * idpPeriod (3 * k) (Δ + 1)) ^ k ≤
      2 ^ (k * (Nat.size k + idpBits (3 * k) (Δ + 1))) := by
    have hkP : k * idpPeriod (3 * k) (Δ + 1) ≤ 2 ^ (Nat.size k + idpBits (3 * k) (Δ + 1)) :=
      bm (Nat.lt_size_self k).le (idpPeriod_lt _ _).le
    calc (k * idpPeriod (3 * k) (Δ + 1)) ^ k ≤ 2 ^ ((Nat.size k + idpBits (3 * k) (Δ + 1)) * k) :=
          bp k hkP
      _ = 2 ^ (k * (Nat.size k + idpBits (3 * k) (Δ + 1))) := by rw [Nat.mul_comm]
  have t3 : vwNeed k (Δ + 1) ≤ 2 ^ Nat.size (vwNeed k (Δ + 1)) := (Nat.lt_size_self _).le
  have t4 : convNeed k = 2 ^ (2 ^ (4 * k + 16)) := by unfold convNeed; rfl
  unfold fbNeed
  rw [hk, t4]
  exact sum4 t2 t3
def eU (K D : ℕ) : ℕ := (2 * (K + K) * D + 1) * (K + K)
def eB1 (K D : ℕ) : ℕ := 2 * (4 * K + 1) + eU K D + 0 + 1
def eK1 (K D : ℕ) : ℕ := eB1 K D * K
def eK2 (K D : ℕ) : ℕ := (2 * (4 * K + 1) * D + 1) * K
def eI (K D : ℕ) : ℕ :=
  eK1 K D + (eK1 K D + 0 + 1) + (eK2 K D + (eK2 K D + 0 + 1)) + 1 + 0 + 1
theorem idpBits_le (K D : ℕ) : idpBits K D ≤ 2 ^ eI K D := by
  unfold idpBits
  simp only
  have hU := bp (K + K) (p2 (2 * (K + K) * D + 1))
  have hb1 := ba (bm (p2 (2 * (4 * K + 1))) hU) one_le
  have hK1 := bp K hb1
  have hK2 := bp K (p2 (2 * (4 * K + 1) * D + 1))
  have h1 := bm hK1 (ba hK1 one_le)
  have h2 := bm hK2 (ba hK2 one_le)
  have := ba (ba h1 h2) one_le
  unfold eI eK1 eK2 eB1 eU
  exact this
def eM (k Δ : ℕ) : ℕ :=
  idpcKap (3 * k) (Δ + 1) + (k + (k + eI (3 * k) (Δ + 1) + 1)) + 1 +
    VW.A.EE (3 * (3 * k)) (Δ + 1 + 1) + 1 + (4 * k + 16) + 1 + 2 + 1
theorem kapM_le (k Δ : ℕ) : kapM k Δ ≤ 2 ^ eM k Δ := by
  have hA := p2 (idpcKap (3 * k) (Δ + 1))
  have hsz : Nat.size k ≤ 2 ^ k := le_trans (Nat.size_le.2 Nat.lt_two_pow_self) (p2 k)
  have hB := bm (p2 k) (ba hsz (idpBits_le (3 * k) (Δ + 1)))
  have hS : Nat.size (vwNeed k (Δ + 1)) ≤ 2 ^ VW.A.EE (3 * (3 * k)) (Δ + 1 + 1) := by
    have e1 : Nat.size (vwNeed k (Δ + 1)) = kap (3 * k) (Δ + 1) := by
      unfold kap vwNeed; rw [show 3 * (3 * k) = 9 * k by ring]
    rw [e1]; exact le_trans (VW.A.kap_le (3 * k) (Δ + 1)) (p2 _)
  have hP : 2 ^ (4 * k + 16) ≤ 2 ^ (4 * k + 16) := le_rfl
  have h3 : (3 : ℕ) ≤ 2 ^ 2 := by norm_num
  have := ba (ba (ba (ba hA hB) hS) hP) h3
  have hk : kapM k Δ = idpcKap (3 * k) (Δ + 1) + k * (Nat.size k + idpBits (3 * k) (Δ + 1)) +
      Nat.size (vwNeed k (Δ + 1)) + 2 ^ (4 * k + 16) + 3 := by unfold kapM; rfl
  rw [hk]
  unfold eM
  exact this
def kpM (C k Δ : ℕ) : ℕ := C + eM k Δ + 9 * k + 2
def outM (C : ℕ) (x : (ℕ × ℕ) × List Unit) : ℕ := C * PARSE.powL (2, C * kapML x, x.2)
theorem outM_poly (C : ℕ) : Poly (outM C) := by
  unfold outM
  have hK : Poly (fun x : (ℕ × ℕ) × List Unit => C * kapML x) :=
    PARSE.pmul (Automatic.Poly.const C) kapML_poly
  exact PARSE.pmul (Automatic.Poly.const C) (Poly.comp PARSE.powL_poly
    (Poly.pair (Automatic.Poly.const 2) (Poly.pair hK PARSE.hp_poly)))
theorem outM_eq (C k Δ : ℕ) :
    outM C ((k, Δ), List.replicate (2 ^ kpM C k Δ) ()) = C * 2 ^ (C * kapM k Δ) := by
  have hl : (List.replicate (2 ^ kpM C k Δ) ()).length = 2 ^ kpM C k Δ := List.length_replicate
  have hpow := p2 (kpM C k Δ)
  have h9 : 9 * k + 2 ≤ (List.replicate (2 ^ kpM C k Δ) ()).length := by
    rw [hl]; unfold kpM at hpow ⊢; omega
  have hCk : C * kapM k Δ ≤ (List.replicate (2 ^ kpM C k Δ) ()).length := by
    rw [hl]
    calc C * kapM k Δ ≤ 2 ^ C * 2 ^ eM k Δ := Nat.mul_le_mul (p2 C) (kapM_le k Δ)
      _ = 2 ^ (C + eM k Δ) := by rw [pow_add]
      _ ≤ 2 ^ kpM C k Δ := Nat.pow_le_pow_right (by norm_num) (by unfold kpM; omega)
  unfold outM
  simp only
  rw [kapML_eq k Δ _ h9, PARSE.powL_eq hCk]
def kfC (C : ℕ) (w : List Bool) : ℕ := kpM C (PARSE.rd w).1 (PARSE.rd (PARSE.rd w).2).1
theorem kpM_poly (C : ℕ) : Poly (fun x : ℕ × ℕ => kpM C x.1 x.2) := by
  unfold kpM eM eI eK1 eK2 eB1 eU VW.A.EE VW.A.eG VW.A.e1 idpcKap
  fun_prop
theorem kfC_poly (C : ℕ) : Poly (kfC C) := by
  have hd : Poly (fun w : List Bool => (PARSE.rd (PARSE.rd w).2).1) :=
    Poly.comp (f := fun w : List Bool => (PARSE.rd w).1) (g := fun w : List Bool => (PARSE.rd w).2)
      PARSE.rd1_poly PARSE.rd2_poly
  unfold kfC
  exact Poly.comp (f := fun x : ℕ × ℕ => kpM C x.1 x.2)
    (g := fun w : List Bool => ((PARSE.rd w).1, (PARSE.rd (PARSE.rd w).2).1))
    (kpM_poly C) (Poly.pair PARSE.rd1_poly hd)
def fM (C : ℕ) (x : List Bool × List Unit) : List Bool :=
  PARSE.encN (outM C (((PARSE.rd x.1).1, (PARSE.rd (PARSE.rd x.1).2).1), x.2))
theorem fM_poly (C : ℕ) : Poly (fM C) := by
  have a1 : Poly (fun x : List Bool × List Unit => (PARSE.rd x.1).1) :=
    Poly.comp (f := fun w : List Bool => (PARSE.rd w).1) PARSE.rd1_poly Poly.fst
  have a2 : Poly (fun x : List Bool × List Unit => (PARSE.rd (PARSE.rd x.1).2).1) :=
    Poly.comp (f := fun w : List Bool => (PARSE.rd (PARSE.rd w).2).1)
      (Poly.comp (f := fun w : List Bool => (PARSE.rd w).1) (g := fun w : List Bool => (PARSE.rd w).2)
        PARSE.rd1_poly PARSE.rd2_poly) Poly.fst
  have h1 : Poly (fun x : List Bool × List Unit =>
      (((PARSE.rd x.1).1, (PARSE.rd (PARSE.rd x.1).2).1), x.2)) := Poly.pair (Poly.pair a1 a2) Poly.snd
  unfold fM
  exact Poly.comp PARSE.encN_poly (Poly.comp (outM_poly C) h1)
theorem f_computable' (C : ℕ) :
    ComputablePairFunction (fun k Δ => C * 2 ^ (C * kapM k Δ)) := by
  apply FourBlockIP350.Main.Bridge.computablePair_of_poly
    (fun k Δ => C * 2 ^ (C * kapM k Δ))
    (fun x => kpM C x.1 x.2) (kfC C) (kfC_poly C)
  · intro a b
    unfold kfC
    rw [PARSE.rd_encNat, PARSE.rd_encNat']
  · exact fM_poly C
  · intro a b
    unfold fM
    rw [PARSE.rd_encNat, PARSE.rd_encNat']
    simp only
    rw [outM_eq, PARSE.encN_eq]
end FourBlockIP350.MN.A
namespace FourBlockIP350.MN
open FourBlockIP350.Main FourBlockIP350.NF OAI.MetricKMedian.Binary
  OAI.MetricKMedian.Binary.Automatic
theorem vw_exists' : ∃ vw : VW, Poly vw ∧ VWSpec vw := A.vw_exists'
theorem parse_exists' : ∃ parse : List Bool → Data4, Poly parse ∧
    ∀ (k n : ℕ) (I : FourBlock k n), 0 < k → 0 < n → parse (encFourBlock I) = data4 I :=
  A.parse_exists'
theorem kf_exists' : ∃ kf : List Bool → ℕ, Poly kf ∧
    ∀ (k n : ℕ) (I : FourBlock k n), 0 < k → 0 < n →
      kf (encFourBlock I) = kapM k (maxLoc I) := A.kf_exists'
theorem kap_ok' (k Δ : ℕ) : fbNeed k (Δ + 1) ≤ 2 ^ kapM k Δ := A.kap_ok' k Δ
theorem f_computable' (C : ℕ) :
    ComputablePairFunction (fun k Δ => C * 2 ^ (C * kapM k Δ)) := A.f_computable' C
end FourBlockIP350.MN

namespace FourBlockIP350.MN
open FourBlockIP350.Main FourBlockIP350.NF OAI.MetricKMedian.Binary
  OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators
attribute [local irreducible] kapM convNeed
theorem bounded_maxLoc {k n : ℕ} (I : FourBlock k n) : I.localPart.Bounded (maxLoc I) := by
  intro i a b
  have h := Finset.le_sup (f := fun p : Fin n × Fin k × Fin k =>
    max (I.localPart.B p.1 p.2.1 p.2.2).natAbs (I.localPart.D p.1 p.2.1 p.2.2).natAbs)
    (Finset.mem_univ (i, a, b))
  have h1 : (I.localPart.B i a b).natAbs ≤ maxLoc I := le_trans (le_max_left _ _) h
  have h2 : (I.localPart.D i a b).natAbs ≤ maxLoc I := le_trans (le_max_right _ _) h
  constructor
  · rw [Int.abs_eq_natAbs]; exact_mod_cast h1
  · rw [Int.abs_eq_natAbs]; exact_mod_cast h2
theorem maxLoc_le {k n Δ : ℕ} (I : FourBlock k n) (hI : I.localPart.Bounded Δ) :
    maxLoc I ≤ Δ := by
  unfold maxLoc maxEntry
  apply Finset.sup_le
  intro p _
  obtain ⟨h1, h2⟩ := hI p.1 p.2.1 p.2.2
  apply max_le
  · zify; simpa using h1
  · zify; simpa using h2
theorem obj_add {R V : Type} [Fintype V] (P : IntegerProgram R V) (a b : V → ℤ) :
    Objective P (a + b) = Objective P a + Objective P b := by
  unfold Objective
  simp [mul_add, Finset.sum_add_distrib]
theorem obj_smul {R V : Type} [Fintype V] (P : IntegerProgram R V) (m : ℤ) (a : V → ℤ) :
    Objective P (m • a) = m * Objective P a := by
  unfold Objective
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring
theorem obj_sum {R V : Type} [Fintype V] (P : IntegerProgram R V) (gs : List (V → ℤ)) :
    Objective P gs.sum = (gs.map (Objective P)).sum := by
  induction gs with
  | nil => simp [Objective]
  | cons g gs ih => simp [obj_add, ih]
theorem obj_sum_nonneg {R V : Type} [Fintype V] (P : IntegerProgram R V) (gs : List (V → ℤ))
    (h : ∀ g ∈ gs, 0 ≤ Objective P g) : 0 ≤ Objective P gs.sum := by
  rw [obj_sum]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
  exact h g hg
theorem trunc_feasible {k n : ℕ} (I : FourBlock k n) (Γ : ℤ) (z : BlockCol k n → ℤ)
    (hz : Feasible (truncI I Γ).program z) : Feasible I.program z := by
  obtain ⟨hm, hl, hu⟩ := hz
  refine ⟨hm, ?_, ?_⟩
  · intro j a ha
    have ha' : I.lower j = some a := ha
    have := hl j _ rfl
    simpa [FourBlock.program, truncI, ha', epOf, tLoL] using this
  · intro j a ha
    have ha' : I.upper j = some a := ha
    have := hu j _ rfl
    simpa [FourBlock.program, truncI, ha', epOf, tHiL] using this
theorem rec_zero {k n : ℕ} (I : FourBlock k n) (Γ : ℤ) (hΓ : 0 ≤ Γ) :
    Feasible (recI I Γ).program 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact Matrix.mulVec_zero _
  · intro j a ha
    simp only [FourBlock.program, recI, Option.some.injEq] at ha
    subst ha
    split_ifs <;> simp [hΓ]
  · intro j a ha
    simp only [FourBlock.program, recI, Option.some.injEq] at ha
    subst ha
    split_ifs <;> simp [hΓ]
theorem rec_step {k n : ℕ} (I : FourBlock k n) (Γ : ℤ) (z g : BlockCol k n → ℤ)
    (hz : Feasible I.program z) (hg : Feasible (recI I Γ).program g) (m : ℕ) :
    Feasible I.program (z + (m : ℤ) • g) := by
  obtain ⟨hm, hl, hu⟩ := hz
  obtain ⟨gm, gl, gu⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · have gm' : I.program.matrix.mulVec g = 0 := by
      simpa [FourBlock.program, recI] using gm
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, gm', hm, smul_zero, add_zero]
  · intro j a ha
    have h1 := hl j a ha
    have h2 := gl j _ rfl
    have h3 : 0 ≤ g j := by
      simpa [FourBlock.program, recI, epOf, show I.lower j = some a from ha] using h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : 0 ≤ (m : ℤ) * g j := mul_nonneg (by positivity) h3
    linarith
  · intro j a ha
    have h1 := hu j a ha
    have h2 := gu j _ rfl
    have h3 : g j ≤ 0 := by
      simpa [FourBlock.program, recI, epOf, show I.upper j = some a from ha] using h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : (m : ℤ) * g j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h3
    linarith
theorem main_correct (vw : VW) (hvw : VWSpec vw) (cmin : CM)
    (hcm : CMSpec dCtx rhoCtx (jtL vw) cmin) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (I : FourBlock k n) (pad : List Unit) (hpad : fbNeed k (maxLoc I + 1) ≤ pad.length) :
    ∃ a : Answer (BlockCol k n), CorrectAnswer I.program a ∧
      mainL vw cmin (data4 I) pad = encAnswer (blockOrder k n) a := by
  set G : ℤ := (gamL (data4 I) : ℤ) with hG
  have hG0 : 0 ≤ G := by positivity
  have hfin1 : FiniteBounds (truncI I G) := ⟨fun _ => rfl, fun _ => rfl⟩
  have hfin2 : FiniteBounds (recI I G) := ⟨fun _ => rfl, fun _ => rfl⟩
  have h1 := FourBlockIP350.MN.C.fb_correct' vw hvw cmin hcm hk hn (truncI I G) (bounded_maxLoc I) hfin1 pad hpad
  have h2 := FourBlockIP350.MN.C.fb_correct' vw hvw cmin hcm hk hn (recI I G) (bounded_maxLoc I) hfin2 pad hpad
  rw [data4_trunc] at h1
  rw [data4_rec] at h2
  unfold mainL
  rw [← hG]
  rcases hr1 : (fbL vw cmin (truncL (data4 I) G) pad).1 with _ | _
  · 
    refine ⟨Answer.infeasible, ?_, by simp [hr1, encAnswer]⟩
    rintro ⟨z, hz⟩
    obtain ⟨zb, hzb, _⟩ := FourBlockIP350.MN.D.trunc_repr' I z hz
    exact h1.2 hr1 ⟨zb, hzb⟩
  · obtain ⟨z1, hopt1, hz1, hv1⟩ := h1.1 hr1
    have hr2 : (fbL vw cmin (recL (data4 I) G) pad).1 = true := by
      by_contra hne
      exact h2.2 (by simpa using hne) ⟨0, rec_zero I G hG0⟩
    obtain ⟨g, hoptg, _, hvg⟩ := h2.1 hr2
    have hz1I : Feasible I.program z1 := trunc_feasible I G z1 hopt1.1
    have hobj1 : ∀ w, Objective (truncI I G).program w = Objective I.program w := fun _ => rfl
    have hobj2 : ∀ w, Objective (recI I G).program w = Objective I.program w := fun _ => rfl
    by_cases hneg : (fbL vw cmin (recL (data4 I) G) pad).2.2 < 0
    · 
      refine ⟨Answer.unbounded, ?_, by simp [hr1, hneg, encAnswer]⟩
      refine ⟨⟨z1, hz1I⟩, fun t => ?_⟩
      have hgneg : Objective I.program g ≤ -1 := by rw [← hobj2, ← hvg]; omega
      refine ⟨z1 + (((Objective I.program z1 - t).toNat + 1 : ℕ) : ℤ) • g,
        rec_step I G z1 g hz1I hoptg.1 _, ?_⟩
      rw [obj_add, obj_smul]
      have hm : Objective I.program z1 - t ≤ (((Objective I.program z1 - t).toNat + 1 : ℕ) : ℤ) - 1 := by
        push_cast; have := Int.self_le_toNat (Objective I.program z1 - t); linarith
      nlinarith
    · 
      refine ⟨Answer.optimum z1 (fbL vw cmin (truncL (data4 I) G) pad).2.2, ⟨⟨hz1I, ?_⟩, ?_⟩, ?_⟩
      · intro w hw
        obtain ⟨zb, hzb, gs, hgs, rfl⟩ := FourBlockIP350.MN.D.trunc_repr' I w hw
        rw [obj_add]
        have hb : Objective I.program z1 ≤ Objective I.program zb := by
          rw [← hobj1, ← hobj1]; exact hopt1.2 zb hzb
        have hs : 0 ≤ Objective I.program gs.sum := by
          apply obj_sum_nonneg
          intro g' hg'
          have := hoptg.2 g' (hgs g' hg')
          rw [hobj2, hobj2] at this
          have h0 : 0 ≤ Objective I.program g := by rw [← hobj2, ← hvg]; omega
          linarith
        linarith
      · rw [hv1]; rfl
      · simp [hr1, hneg, encAnswer, encVector, hz1]
abbrev PosInst4 := {x : Σ p : ℕ × ℕ, FourBlock p.1 p.2 // 0 < x.1.1 ∧ 0 < x.1.2}

theorem main_glue :
    ∃ P : IntMul.MultitapeTM, ∃ f : ℕ → ℕ → ℕ, ComputablePairFunction f ∧
    ∃ d : ℕ, ∀ k n Δ : ℕ, 0 < k → 0 < n → 0 < Δ →
      ∀ I : FourBlock k n, I.localPart.Bounded Δ →
      ∃ a : Answer (BlockCol k n), CorrectAnswer I.program a ∧
        ComputesWithin P (encFourBlock I) (encAnswer (blockOrder k n) a)
          (f k Δ * (1 + (encFourBlock I).length)^d) := by
  obtain ⟨vw, hvwP, hvw⟩ := vw_exists'
  have hc := FourBlockIP350.CV.convic_poly (β := Ctx) dCtx rhoCtx FourBlockIP350.MN.B.dCtx_poly' FourBlockIP350.MN.B.rhoCtx_poly' (jtL vw) (FourBlockIP350.MN.B.jt_poly' vw hvwP)
  obtain ⟨cmin, hcmP, hcm⟩ := hc
  have hce : ∀ e : ℕ, FourBlockIP350.MN.convNeed e = FourBlockIP350.CV.convNeed e := by
    intro e; unfold FourBlockIP350.MN.convNeed FourBlockIP350.CV.convNeed; rfl
  have hcm' : CMSpec dCtx rhoCtx (jtL vw) cmin := by
    intro ctx pad h1 h2 h3
    rw [hce] at h2
    exact hcm ctx pad h1 h2 h3
  clear hcm
  obtain ⟨parse, hparseP, hparse⟩ := parse_exists'
  obtain ⟨kf, hkfP, hkf⟩ := kf_exists'
  have hfP : Poly (fun x : List Bool × List Unit => mainAlgWith parse vw cmin x) := by
    have hg : Poly (fun x : List Bool × List Unit => (parse x.1, x.2)) :=
      Poly.pair (Poly.comp hparseP Poly.fst) Poly.snd
    exact Poly.comp (f := fun x : Data4 × List Unit => mainL vw cmin x.1 x.2)
      (g := fun x : List Bool × List Unit => (parse x.1, x.2)) (FourBlockIP350.MN.B.main_poly' vw cmin hvwP hcmP) hg
  let ea : PosInst4 → List Bool := fun a => encFourBlock a.1.2
  let κ : PosInst4 → ℕ := fun a => kapM a.1.1.1 (maxLoc a.1.2)
  obtain ⟨C, P, hP⟩ := Bridge.intmul_fpt_of_poly ea κ
    (fun a => mainAlgWith parse vw cmin (ea a, List.replicate (2 ^ κ a) ())) kf hkfP
    (fun a => hkf a.1.1.1 a.1.1.2 a.1.2 a.2.1 a.2.2) _ hfP (fun _ => rfl)
  refine ⟨P, fun k Δ => C * 2 ^ (C * kapM k Δ), f_computable' C, C, ?_⟩
  intro k n Δ hk hn _ I hI
  have hpad : fbNeed k (maxLoc I + 1) ≤
      (List.replicate (2 ^ kapM k (maxLoc I)) ()).length := by
    rw [List.length_replicate]
    exact kap_ok' k (maxLoc I)
  obtain ⟨a, ha, henc⟩ := main_correct vw hvw cmin hcm' hk hn I _ hpad
  refine ⟨a, ha, ?_⟩
  obtain ⟨t, ht, hrun⟩ := hP ⟨⟨(k, n), I⟩, hk, hn⟩
  refine ⟨t, le_trans ht ?_, ?_⟩
  · show C * 2 ^ (C * kapM k (maxLoc I)) * ((encFourBlock I).length + 1) ^ C ≤
      C * 2 ^ (C * kapM k Δ) * (1 + (encFourBlock I).length) ^ C
    rw [Nat.add_comm (encFourBlock I).length 1]
    have hm := kapM_mono k (maxLoc_le I hI)
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left C hm)
  · have : mainAlgWith parse vw cmin
        (encFourBlock I, List.replicate (2 ^ kapM k (maxLoc I)) ()) =
        encAnswer (blockOrder k n) a := by
      show mainL vw cmin (parse (encFourBlock I)) (List.replicate (2 ^ kapM k (maxLoc I)) ()) = _
      rw [hparse k n I hk hn]
      exact henc
    have hrun' : P.HaltsWithOutput (encFourBlock I) [] t (mainAlgWith parse vw cmin
        (encFourBlock I, List.replicate (2 ^ kapM k (maxLoc I)) ())) := hrun
    rw [this] at hrun'
    exact hrun'
end FourBlockIP350.MN

open FourBlockIP350.Main in
theorem solution :
    ∃ P : IntMul.MultitapeTM, ∃ f : ℕ → ℕ → ℕ, ComputablePairFunction f ∧
    ∃ d : ℕ, ∀ k n Δ : ℕ, 0 < k → 0 < n → 0 < Δ →
      ∀ I : FourBlock k n, I.localPart.Bounded Δ →
      ∃ a : Answer (BlockCol k n), CorrectAnswer I.program a ∧
        ComputesWithin P (encFourBlock I) (encAnswer (blockOrder k n) a)
          (f k Δ * (1 + (encFourBlock I).length)^d) := FourBlockIP350.MN.main_glue
