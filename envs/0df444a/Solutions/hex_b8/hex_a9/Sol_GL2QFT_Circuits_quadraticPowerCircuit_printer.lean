-- Prove2me | solution 1 for GL2QFT.Circuits.quadraticPowerCircuit_printer
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T14:11:57.535156+00:00
-- url     : https://prove2.me/submissions/609f958c-b083-4424-90f5-22d56618803a

import Definitions.hex_f3.hex_4d.Def_GL2QFT_Circuits_BranchOutputCircuit
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_4d.hex_1e.Def_GL2QFT_Circuits_QuadraticPowerCircuit


-- Polynomial-time builders adapted from dmitry's accepted Apache-2.0
-- Prove2Me submission b21c5de7-7614-4c40-845e-0dfba8fad98f.
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open BaseFieldProgramCoreRL
namespace BranchPrinterCoreRL
lemma natBits_length_le_iff {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  constructor
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => exact Nat.two_pow_pos k
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; exact Nat.two_pow_pos k
      · have hb_ne : ¬ (n = 0 ∧ b = false) := by rintro ⟨rfl, rfl⟩; simp [Nat.bit] at hn0
        have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        rw [hbits, List.length_cons] at h
        cases k with
        | zero => omega
        | succ k =>
          have hn : n < 2 ^ k := ih (by omega)
          rw [Nat.pow_succ', Nat.bit_val]
          cases b <;> simp <;> omega
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => simp
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; simp
      · have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        cases k with
        | zero => rw [Nat.pow_zero] at h; exact absurd (Nat.lt_one_iff.mp h) hn0
        | succ k =>
          rw [hbits, List.length_cons]
          have hn : n < 2 ^ k := by
            rw [Nat.pow_succ', Nat.bit_val] at h
            cases b <;> simp at h <;> omega
          have := ih hn
          omega


lemma filter_range_lt_eq {N n : ℕ} (hn : n ≤ N) :
    (List.range N).filter (fun i => decide (i < n)) = List.range n := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  rw [hd, List.range_add, List.filter_append]
  have h1 : (List.range n).filter (fun i => decide (i < n)) = List.range n :=
    List.filter_eq_self.mpr fun a ha => by rw [List.mem_range] at ha; exact decide_eq_true ha
  have h2 : ((List.range d).map (fun j => n + j)).filter (fun i => decide (i < n)) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; simp
  rw [h1, h2, List.append_nil]


lemma digitW_pos (D : FieldData) : 1 ≤ D.digitW :=
  Nat.clog_pos (by decide) D.hp.two_le


lemma digitW_le_labW (D : FieldData) : D.digitW ≤ D.labW := by
  unfold FieldData.digitW FieldData.labW
  have hpq : D.p ≤ D.q ^ 2 := by
    have hq2 : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
    have hp_q : D.p ≤ D.q := by
      change D.p ≤ D.p ^ D.r
      exact Nat.le_self_pow D.hr.ne' D.p
    exact le_trans hp_q hq2
  exact Nat.clog_mono_right 2 hpq


lemma digitW_eq_bits_length (D : FieldData) : D.digitW = (D.p - 1).bits.length := by
  have hp2 : 2 ≤ D.p := D.hp.two_le
  have hle : D.digitW ≤ (D.p - 1).bits.length := by
    unfold FieldData.digitW
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have hlt := natBits_length_le_iff.mp (le_refl (D.p - 1).bits.length)
    omega
  have hge : (D.p - 1).bits.length ≤ D.digitW := by
    rw [natBits_length_le_iff]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) D.p
    change D.p ≤ 2 ^ D.digitW at hp
    omega
  omega


lemma natBits_getElem?_getD (n i : ℕ) : n.bits[i]?.getD false = n.testBit i := by
  induction n using Nat.binaryRec generalizing i with
  | zero => simp
  | bit b n ih =>
    cases i with
    | zero =>
      by_cases h : Nat.bit b n = 0
      · have hb : b = false := by
          cases b <;> [rfl; exact absurd h (by simp [Nat.bit])]
        subst hb; simp at h; subst h; simp
      · rw [Nat.bits_append_bit _ _ (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
        simp
    | succ i =>
      by_cases h : Nat.bit b n = 0
      · have hb : b = false := by
          cases b <;> [rfl; exact absurd h (by simp [Nat.bit])]
        subst hb; simp at h; subst h; simp
      · rw [Nat.bits_append_bit _ _ (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
        simp [ih i, Nat.testBit_bit_succ]


lemma decodeBits_bits (n : ℕ) : decodeBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [decodeBits]
  | bit b n ih =>
    by_cases h0 : Nat.bit b n = 0
    · have hb : b = false := by cases b <;> [rfl; exact absurd h0 (by simp [Nat.bit])]
      subst hb; simp at h0; subst h0; simp [decodeBits]
    · rw [Nat.bits_append_bit n b (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
      simp only [decodeBits, ih, Nat.bit_val]
      cases b <;> simp <;> ring


section PolyTimeBuilders
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

lemma polyTime_of_automatic_str {f : Str → Str} (hf : Automatic.Poly f) :
    PolyTimeComputable f := by
  rcases hf with ⟨P⟩
  exact ⟨((BooleanLists.packProgram.comp P).comp BooleanLists.unpackProgram).stock⟩

lemma poly_natAdd_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x + b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_add (Automatic.Poly.pair ha hb)

lemma poly_natSub_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x - b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_sub (Automatic.Poly.pair ha hb)

lemma poly_natMul_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x * b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_mul (Automatic.Poly.pair ha hb)

lemma poly_boolAnd_comp {α : Type} [Automatic.Coding α] {a b : α → Bool}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x && b x) :=
  Automatic.Poly.comp Automatic.Poly.bool_and (Automatic.Poly.pair ha hb)

lemma poly_boolNot_comp {α : Type} [Automatic.Coding α] {a : α → Bool}
    (ha : Automatic.Poly a) : Automatic.Poly (fun x => !a x) :=
  Automatic.Poly.comp Automatic.Poly.bool_not ha

lemma poly_append_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {a b : α → List β} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => a x ++ b x) :=
  Automatic.Poly.comp Automatic.Poly.list_append (Automatic.Poly.pair ha hb)

lemma poly_cons_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    {a : α → β} {b : α → List β} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => a x :: b x) :=
  Automatic.Poly.comp Automatic.Poly.list_cons (Automatic.Poly.pair ha hb)

lemma poly_natBits : Automatic.Poly Nat.bits :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

lemma poly_natBits_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bits) := by
  rcases hf with ⟨Pf⟩; rcases poly_natBits with ⟨Pb⟩
  exact ⟨(Pf.comp Pb).congr _ (fun _ => rfl)⟩

lemma poly_natBodd_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bodd) := by
  rcases hf with ⟨Pf⟩; exact ⟨(Pf.comp PolyProgram.natOdd).congr _ (fun _ => rfl)⟩

lemma poly_listReverse {α : Type} [Automatic.Coding α] [Inhabited α] :
    Automatic.Poly (List.reverse : List α → List α) :=
  ⟨PolyProgram.listReverse Automatic.enc default⟩

lemma poly_listReverse_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    [Inhabited β] {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => (l x).reverse) := by
  rcases hl with ⟨Pl⟩
  exact ⟨(Pl.comp (PolyProgram.listReverse Automatic.enc default)).congr _ (fun _ => rfl)⟩

lemma poly_list_indices_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    [Inhabited β] {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => List.range (l x).length) := by
  rcases hl with ⟨Pl⟩
  rcases (Automatic.Poly.list_indices : Automatic.Poly fun xs : List β => List.range xs.length) with ⟨Pi⟩
  exact ⟨(Pl.comp Pi).congr _ (fun _ => rfl)⟩

lemma poly_comp_fst {α β γ : Type} [Automatic.Coding α] [Automatic.Coding β] [Automatic.Coding γ]
    {f : α → γ} (hf : Automatic.Poly f) : Automatic.Poly (fun x : α × β => f x.1) :=
  Automatic.Poly.comp hf Automatic.Poly.fst

lemma decodeBits_eq_foldl (bs : List Bool) :
    decodeBits bs = bs.reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [decodeBits, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    cases b <;> simp <;> ring

lemma poly_decodeBits : Automatic.Poly decodeBits := by
  have hstep : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) :=
    poly_natAdd_comp
      (poly_natMul_comp (Automatic.Poly.const 2) Automatic.Poly.fst)
      (Automatic.Poly.ite Automatic.Poly.snd (Automatic.Poly.const 1) (Automatic.Poly.const 0))
  have hfold : Automatic.Poly
      (fun x : List Bool × ℕ => List.foldl (fun acc b => 2 * acc + if b then 1 else 0) x.2 x.1) := by
    rcases hstep with ⟨Ps⟩
    refine ⟨PolyProgram.listFoldLinear Ps false 1 fun b a => ?_⟩
    have hstep_le : (2 * b + if a then 1 else 0).bits.length ≤ b.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have hb0 := natBits_length_le_iff.mp (le_refl b.bits.length)
      cases a <;> simp <;> omega
    exact hstep_le.trans (by change _ ≤ b.bits.length + 1 * (2 * (encodeBool a).length + 1); omega)
  rcases poly_listReverse (α := Bool) with ⟨Prev⟩
  rcases (Automatic.Poly.const (0 : ℕ) : Automatic.Poly fun _ : List Bool => (0 : ℕ)) with ⟨P0⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Prev.fanout P0).comp Pfold).congr decodeBits (fun bs => (decodeBits_eq_foldl bs).symm)⟩

lemma poly_decodeBits_comp {α : Type} [Automatic.Coding α] {bs : α → List Bool}
    (hbs : Automatic.Poly bs) : Automatic.Poly (fun x => decodeBits (bs x)) := by
  rcases hbs with ⟨Pbs⟩; rcases poly_decodeBits with ⟨Pd⟩
  exact ⟨(Pbs.comp Pd).congr _ (fun _ => rfl)⟩

def prodList (as : List ℕ) : ℕ := as.foldl (· * ·) 1

lemma natBits_mul_length_le (x y : ℕ) :
    (x * y).bits.length ≤ x.bits.length + y.bits.length := by
  rw [natBits_length_le_iff, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (natBits_length_le_iff.mp le_rfl) (natBits_length_le_iff.mp le_rfl)

lemma poly_prodList : Automatic.Poly prodList := by
  have hfold : Automatic.Poly (fun x : List ℕ × ℕ => List.foldl (· * ·) x.2 x.1) := by
    rcases (Automatic.Poly.nat_mul : Automatic.Poly (fun p : ℕ × ℕ => p.1 * p.2)) with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop 0 1 fun b a => ?_⟩
    exact (natBits_mul_length_le b a).trans (by change _ ≤ b.bits.length + 1 * (2 * a.bits.length + 1); omega)
  rcases (Automatic.Poly.identity : Automatic.Poly (fun as : List ℕ => as)) with ⟨Pid⟩
  rcases (Automatic.Poly.const (1 : ℕ) : Automatic.Poly (fun _ : List ℕ => (1 : ℕ))) with ⟨P1⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Pid.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

lemma poly_prodList_comp {α : Type} [Automatic.Coding α] {as : α → List ℕ}
    (has : Automatic.Poly as) : Automatic.Poly (fun x => prodList (as x)) := by
  rcases has with ⟨Pas⟩; rcases poly_prodList with ⟨Pp⟩
  exact ⟨(Pas.comp Pp).congr _ (fun _ => rfl)⟩

lemma prodList_replicate (n p : ℕ) : prodList (List.replicate n p) = p ^ n := by
  unfold prodList
  have h : ∀ acc, (List.replicate n p).foldl (· * ·) acc = acc * p ^ n := fun acc => by
    induction n generalizing acc with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, pow_succ', mul_assoc]
  simpa using h 1

lemma flatMap_pair_length (bs : List Bool) :
    (bs.flatMap (fun β => [true, β])).length = 2 * bs.length := by
  induction bs with | nil => simp | cons _ _ ih => simp; omega

lemma encBin_length (m : ℕ) : (encBin m).length = 2 * m.bits.length + 2 := by
  simp only [encBin, List.length_append, List.length_cons, List.length_nil, flatMap_pair_length]

lemma flatMap_pair_getElem_even (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j]'(by rw [flatMap_pair_length]; omega) = true := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using ih j (by simpa using hj)

lemma flatMap_pair_getElem_odd (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j + 1]'(by rw [flatMap_pair_length]; omega) = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega] using ih j (by simpa using hj)

lemma encBin_getElem?_even {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j]? = some true := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_even m.bits j hj)

lemma encBin_getElem?_odd {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j + 1]? = some m.bits[j] := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_odd m.bits j hj)

lemma encBin_getElem?_end (m : ℕ) :
    (encBin m)[2 * m.bits.length]? = some false := by
  simp only [encBin]
  rw [List.getElem?_append_right (by rw [flatMap_pair_length]), flatMap_pair_length, Nat.sub_self]
  rfl

def binEndAfter (xs : List Bool) (start : ℕ) : ℕ :=
  ((List.range xs.length).filter (fun i => decide (start ≤ i) && !Nat.bodd i && !xs[i]?.getD false)).head?.getD 0

lemma poly_binEndAfter_pair :
    Automatic.Poly (fun p : List Bool × ℕ => binEndAfter p.1 p.2) := by
  unfold binEndAfter
  have hidx := poly_list_indices_comp (Automatic.Poly.fst : Automatic.Poly fun p : List Bool × ℕ => p.1)
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && !Nat.bodd x.2 && !x.1.1[x.2]?.getD false) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (poly_boolNot_comp (poly_natBodd_comp Automatic.Poly.snd)))
      (poly_boolNot_comp
        (Automatic.Poly.list_getD_comp false
          (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd))
  exact Automatic.Poly.list_head_comp 0 (Automatic.Poly.list_filter hpred hidx)

lemma poly_binEndAfter_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => binEndAfter (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_binEndAfter_pair with ⟨Pb⟩
  exact ⟨((Pxs.fanout Ps).comp Pb).congr _ (fun _ => rfl)⟩

def parseBinFrom (xs : List Bool) (start : ℕ) : ℕ :=
  decodeBits
    (((List.range xs.length).filter
      (fun i => decide (start ≤ i) && decide (i < binEndAfter xs start) && Nat.bodd i)).map
      (fun i => xs[i]?.getD false))

lemma poly_parseBinFrom_pair :
    Automatic.Poly (fun p : List Bool × ℕ => parseBinFrom p.1 p.2) := by
  unfold parseBinFrom
  have hidx := poly_list_indices_comp (Automatic.Poly.fst : Automatic.Poly fun p : List Bool × ℕ => p.1)
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && decide (x.2 < binEndAfter x.1.1 x.1.2) && Nat.bodd x.2) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (Automatic.Poly.nat_lt_comp Automatic.Poly.snd
          (poly_binEndAfter_comp
            (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst)
            (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))))
      (poly_natBodd_comp Automatic.Poly.snd)
  have hget : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ => x.1.1[x.2]?.getD false) :=
    Automatic.Poly.list_getD_comp false
      (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd
  exact poly_decodeBits_comp (Automatic.Poly.list_map hget (Automatic.Poly.list_filter hpred hidx))

lemma poly_parseBinFrom_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => parseBinFrom (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_parseBinFrom_pair with ⟨Pp⟩
  exact ⟨((Pxs.fanout Ps).comp Pp).congr _ (fun _ => rfl)⟩

lemma head?_filter_range {N E : ℕ} (p : ℕ → Bool) (hEN : E < N)
    (hpre : ∀ i < E, p i = false) (hpE : p E = true) :
    ((List.range N).filter p).head?.getD 0 = E := by
  obtain ⟨d, hN⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hEN)
  have hr : List.range N = List.range E ++ E :: (List.range d).map (fun t => E + 1 + t) := by
    rw [hN, List.range_add, List.range_succ]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hr, List.filter_append]
  have hnil : (List.range E).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun i hi => by rw [List.mem_range] at hi; simp [hpre i hi]
  rw [hnil, List.nil_append, List.filter_cons, hpE]; rfl

lemma binEndAfter_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    binEndAfter (pre ++ encBin m ++ suf) pre.length = pre.length + 2 * m.bits.length := by
  rcases heven with ⟨s, hs⟩; unfold binEndAfter
  have hlen : pre.length + 2 * m.bits.length < (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, encBin_length]; omega
  refine head?_filter_range _ hlen ?_ ?_
  · intro i hi
    by_cases hsi : i < pre.length
    · simp [show ¬ (pre.length ≤ i) by omega]
    · have hsub_len : i - pre.length < (encBin m).length := by rw [encBin_length]; omega
      by_cases hb : Nat.bodd i
      · simp [hb]
      · have hbi : Nat.bodd (i - pre.length) = false := by
          have hbe : Nat.bodd (2 * s) = false := by simp [Nat.bodd_mul]
          have hieq : i = 2 * s + (i - 2 * s) := by omega
          rw [hs] at *; have hadd := congrArg Nat.bodd hieq
          rw [Nat.bodd_add, hbe, Bool.false_xor] at hadd; rw [← hadd]; simpa using hb
        have heq_two : i - pre.length = 2 * ((i - pre.length) / 2) := by
          have hmod : (i - pre.length) % 2 = 0 := by rw [Nat.mod_two_of_bodd, hbi]; rfl
          omega
        have hj : (i - pre.length) / 2 < m.bits.length := by omega
        have hget : (pre ++ encBin m ++ suf)[i]? = some true := by
          rw [List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left hsub_len, heq_two]
          exact encBin_getElem?_even hj
        rw [hget]; simp
  · have hsub_len : 2 * m.bits.length < (encBin m).length := by rw [encBin_length]; omega
    have hb : Nat.bodd (pre.length + 2 * m.bits.length) = false := by rw [hs, ← Nat.mul_add, Nat.bodd_mul]; simp
    have hget : (pre ++ encBin m ++ suf)[pre.length + 2 * m.bits.length]? = some false := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hsub_len]
      exact encBin_getElem?_end m
    rw [hget]; simp [hb]

lemma filter_range_odd_between (N s k : ℕ) (hN : 2 * s + 2 * k ≤ N) :
    (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) =
      (List.range k).map (fun j => 2 * s + 2 * j + 1) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil]
    apply List.filter_eq_nil_iff.mpr; intro i _; simp
  | succ k ih =>
    have hk : 2 * s + 2 * k + 1 < N := by omega
    have hr : (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
        (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) ++
          [2 * s + 2 * k + 1] := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
      have hsplit : List.range N = List.range (2 * s + 2 * k) ++
          [2 * s + 2 * k, 2 * s + 2 * k + 1] ++ (List.range d).map (fun t => 2 * s + 2 * k + 2 + t) := by
        rw [hd, List.range_add, List.range_succ, List.range_succ]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hsplit]
      have hnil_left1 : (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) :=
        List.filter_congr fun i hi => by rw [List.mem_range] at hi; simp [hi, show i < 2 * s + 2 * (k + 1) by omega]
      have hnil_right0 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hnil_right1 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hmid0 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] := by
        simp [show ¬ (2 * s + 2 * k + 1 < 2 * s + 2 * k) by omega]
      have hb_even : Nat.bodd (2 * s + 2 * k) = false := by rw [← Nat.mul_add, Nat.bodd_mul]; simp
      have hmid1 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          [2 * s + 2 * k + 1] := by
        simp [hb_even, show 2 * s ≤ 2 * s + 2 * k + 1 by omega, show 2 * s + 2 * k + 1 < 2 * s + 2 * (k + 1) by omega]
      simp only [List.filter_append, hnil_left1, hmid0, hmid1, hnil_right0, hnil_right1, List.append_nil]
    rw [hr, ih (by omega), List.range_succ, List.map_append]; rfl

lemma parseBinFrom_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    parseBinFrom (pre ++ encBin m ++ suf) pre.length = m := by
  rcases heven with ⟨s, hs⟩
  rw [parseBinFrom, binEndAfter_eq pre m suf ⟨s, hs⟩, hs]
  have hN : 2 * s + 2 * m.bits.length ≤ (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, hs, encBin_length]; omega
  rw [filter_range_odd_between _ s m.bits.length hN]
  have hmap : ((List.range m.bits.length).map (fun j => 2 * s + 2 * j + 1)).map
      (fun i => (pre ++ encBin m ++ suf)[i]?.getD false) = m.bits := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range]
      have hget : (pre ++ encBin m ++ suf)[2 * s + 2 * j + 1]? = some m.bits[j] := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show 2 * s + 2 * j + 1 - pre.length = 2 * j + 1 by omega,
          List.getElem?_append_left (by rw [encBin_length]; omega)]
        exact encBin_getElem?_odd hj1
      rw [hget, Option.getD_some]
  rw [hmap, decodeBits_bits]

def tokenEnds (xs : List Bool) : List ℕ :=
  (List.range xs.length).filter (fun i => !Nat.bodd i && !xs[i]?.getD true)

def tokenStarts (xs : List Bool) : List ℕ :=
  0 :: (tokenEnds xs).map (· + 2)

lemma poly_tokenStarts : Automatic.Poly tokenStarts := by
  unfold tokenStarts tokenEnds
  have hidx := poly_list_indices_comp (Automatic.Poly.identity : Automatic.Poly fun xs : List Bool => xs)
  have hpred : Automatic.Poly (fun x : List Bool × ℕ => !Nat.bodd x.2 && !x.1[x.2]?.getD true) :=
    poly_boolAnd_comp
      (poly_boolNot_comp (poly_natBodd_comp Automatic.Poly.snd))
      (poly_boolNot_comp (Automatic.Poly.list_getD_comp true Automatic.Poly.fst Automatic.Poly.snd))
  exact poly_cons_comp (Automatic.Poly.const 0)
    (Automatic.Poly.list_map
      (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 2))
      (Automatic.Poly.list_filter hpred hidx))

def encBinList (ms : List ℕ) : List Bool := ms.flatMap encBin

lemma encBinList_length_even (ms : List ℕ) : ∃ s, (encBinList ms).length = 2 * s := by
  induction ms with
  | nil => exact ⟨0, rfl⟩
  | cons m ms ih =>
    rcases ih with ⟨s, hs⟩
    dsimp only [encBinList] at hs
    refine ⟨m.bits.length + 1 + s, ?_⟩
    simp only [encBinList, List.flatMap_cons, List.length_append, encBin_length, hs]
    ring

lemma tokenEnds_encBin_append (m : ℕ) (rest : List Bool) :
    tokenEnds (encBin m ++ rest) = 2 * m.bits.length :: (tokenEnds rest).map (· + (encBin m).length) := by
  unfold tokenEnds
  have hlen : (encBin m ++ rest).length = 2 * m.bits.length + 2 + rest.length := by
    simp only [List.length_append, encBin_length]
  rw [hlen, List.range_add (n := 2 * m.bits.length + 2) (m := rest.length),
    List.range_add (n := 2 * m.bits.length) (m := 2), List.filter_append, List.filter_append]
  have hpre : (List.range (2 * m.bits.length)).filter
      (fun i => !Nat.bodd i && !(encBin m ++ rest)[i]?.getD true) = [] := by
    refine List.filter_eq_nil_iff.mpr fun i hi => ?_
    rw [List.mem_range] at hi
    by_cases hbi : Nat.bodd i = true
    · simp [hbi]
    · have hb_false : Nat.bodd i = false := Bool.eq_false_iff.mpr hbi
      have hdiv := Nat.bodd_add_div2 i
      rw [Nat.div2_val, hb_false] at hdiv
      have heq : i = 2 * (i / 2) := by simp at hdiv; exact hdiv.symm
      have hget : (encBin m ++ rest)[i]? = some true := by
        rw [List.getElem?_append_left (by rw [encBin_length]; omega), heq]
        exact encBin_getElem?_even (by omega)
      simp [hb_false, hget]
  have hmid : ((List.range 2).map (2 * m.bits.length + ·)).filter
      (fun i => !Nat.bodd i && !(encBin m ++ rest)[i]?.getD true) = [2 * m.bits.length] := by
    have h0 : Nat.bodd (2 * m.bits.length) = false := by simp [Nat.bodd_mul]
    have h1 : Nat.bodd (2 * m.bits.length + 1) = true := by simp [Nat.bodd_add, Nat.bodd_mul]
    have hg0 : (encBin m ++ rest)[2 * m.bits.length]? = some false := by
      rw [List.getElem?_append_left (by rw [encBin_length]; omega)]
      exact encBin_getElem?_end m
    simp [List.range_succ, h0, h1, hg0]
  have hrst : ((List.range rest.length).map (2 * m.bits.length + 2 + ·)).filter
      (fun i => !Nat.bodd i && !(encBin m ++ rest)[i]?.getD true) =
      ((List.range rest.length).filter (fun i => !Nat.bodd i && !rest[i]?.getD true)).map (· + (encBin m).length) := by
    rw [List.filter_map]
    have hfilt_eq : (List.range rest.length).filter
        ((fun i => !Nat.bodd i && !(encBin m ++ rest)[i]?.getD true) ∘ fun x => 2 * m.bits.length + 2 + x) =
        (List.range rest.length).filter (fun i => !Nat.bodd i && !rest[i]?.getD true) := by
      apply List.filter_congr; intro j hj
      have hbe : Nat.bodd (2 * m.bits.length + 2 + j) = Nat.bodd j := by
        rw [show 2 * m.bits.length + 2 + j = 2 * (m.bits.length + 1) + j by omega,
          Nat.bodd_add, Nat.bodd_mul]; simp
      have hget : (encBin m ++ rest)[2 * m.bits.length + 2 + j]? = rest[j]? := by
        rw [List.getElem?_append_right (by rw [encBin_length]; omega), encBin_length,
          show 2 * m.bits.length + 2 + j - (2 * m.bits.length + 2) = j by omega]
      simp [Function.comp, hbe, hget]
    rw [hfilt_eq]
    refine List.map_congr_left fun k _ => ?_
    rw [encBin_length]; omega
  rw [hpre, hmid, hrst, List.nil_append, List.singleton_append]

lemma tokenStarts_encBin_append_getElem? (m : ℕ) (rest : List Bool) (j : ℕ) :
    (tokenStarts (encBin m ++ rest))[j + 1]? = ((tokenStarts rest)[j]?).map (· + (encBin m).length) := by
  unfold tokenStarts
  rw [tokenEnds_encBin_append, List.map_cons, List.map_map]
  cases j with
  | zero => simp [encBin_length]
  | succ j =>
    simp only [List.getElem?_cons_succ, List.getElem?_map]
    cases (tokenEnds rest)[j]? with
    | none => simp
    | some v => simp [Function.comp, Nat.add_assoc, Nat.add_comm 2 (encBin m).length]

lemma tokenStarts_encBinList (ms : List ℕ) (suf : List Bool) (j : ℕ) (hj : j < ms.length) :
    (tokenStarts (encBinList ms ++ suf))[j]?.getD 0 = (encBinList (ms.take j)).length := by
  induction ms generalizing j with
  | nil => simp at hj
  | cons m ms ih =>
    cases j with
    | zero => simp [tokenStarts, encBinList]
    | succ j =>
      simp only [encBinList, List.flatMap_cons, List.append_assoc, List.take_succ_cons, List.length_append]
      rw [tokenStarts_encBin_append_getElem?]
      have hj' : j < ms.length := by simpa using hj
      have ihj := ih j hj'
      cases hg : (tokenStarts (encBinList ms ++ suf))[j]? with
      | none =>
        exfalso
        have hlen : j < (tokenStarts (encBinList ms ++ suf)).length := by
          clear hj ih ihj hg
          induction ms generalizing j with
          | nil => simp at hj'
          | cons m' ms' ih2 =>
            cases j with
            | zero => simp [tokenStarts]
            | succ j' =>
              have hj'' : j' < ms'.length := by simp at hj'; exact hj'
              have hlt' := ih2 j' hj''
              simp only [encBinList, List.flatMap_cons, List.append_assoc, tokenStarts,
                tokenEnds_encBin_append, List.map_cons, List.map_map, List.length_cons, List.length_map] at hlt' ⊢
              exact Nat.succ_lt_succ hlt'
        exact absurd hg (ne_of_eq_of_ne (List.getElem?_eq_getElem hlen) (Option.some_ne_none _))
      | some v =>
        dsimp only [encBinList] at hg ihj ⊢
        rw [hg, Option.getD_some] at ihj
        rw [hg]
        simp only [Option.map_some, Option.getD_some, ihj, Nat.add_comm]

lemma parseBinFrom_tokenStarts (ms : List ℕ) (suf : List Bool) (j : ℕ) (hj : j < ms.length) :
    parseBinFrom (encBinList ms ++ suf) ((tokenStarts (encBinList ms ++ suf))[j]?.getD 0) = ms[j] := by
  rw [tokenStarts_encBinList ms suf j hj]
  have hsplit : ms = ms.take j ++ [ms[j]] ++ ms.drop (j + 1) := by
    have h1 := List.take_append_drop j ms
    have h2 : ms.drop j = [ms[j]] ++ ms.drop (j + 1) := by simpa using List.drop_eq_getElem_cons hj
    exact h1.symm.trans (congrArg (ms.take j ++ ·) h2) |>.trans (List.append_assoc _ _ _).symm
  have hstr : encBinList ms ++ suf = encBinList (ms.take j) ++ encBin ms[j] ++ (encBinList (ms.drop (j + 1)) ++ suf) := by
    conv_lhs => rw [hsplit]
    simp only [encBinList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [hstr]
  exact parseBinFrom_eq _ _ _ (encBinList_length_even _)

def pRaw (xs : List Bool) : ℕ := parseBinFrom xs 0

def pEndRaw (xs : List Bool) : ℕ := binEndAfter xs 0

def rRaw (xs : List Bool) : ℕ := parseBinFrom xs (pEndRaw xs + 2)

def qRaw (xs : List Bool) : ℕ :=
  prodList (((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map (fun _ => pRaw xs))

def dWRaw (xs : List Bool) : ℕ := (pRaw xs - 1).bits.length

def labWRaw (xs : List Bool) : ℕ := (qRaw xs * qRaw xs - 1).bits.length

def expBitsRaw (xs : List Bool) : List Bool := (qRaw xs - 2).bits

def negFRaw (xs : List Bool) : List ℕ :=
  ((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map fun j =>
    if parseBinFrom xs ((tokenStarts xs)[2 + j]?.getD 0) = 0 then 0
    else pRaw xs - parseBinFrom xs ((tokenStarts xs)[2 + j]?.getD 0)

lemma poly_pRaw : Automatic.Poly pRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity (Automatic.Poly.const 0)

lemma poly_pEndRaw : Automatic.Poly pEndRaw :=
  poly_binEndAfter_comp Automatic.Poly.identity (Automatic.Poly.const 0)

lemma poly_rRaw : Automatic.Poly rRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity
    (poly_natAdd_comp poly_pEndRaw (Automatic.Poly.const 2))

lemma poly_qRaw : Automatic.Poly qRaw := by
  unfold qRaw
  have hfilt : Automatic.Poly (fun xs : List Bool => (List.range xs.length).filter (fun i => decide (i < rRaw xs))) :=
    Automatic.Poly.list_filter (f := fun xs i => decide (i < rRaw xs))
      (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp poly_rRaw Automatic.Poly.fst))
      (poly_list_indices_comp Automatic.Poly.identity)
  exact poly_prodList_comp (Automatic.Poly.list_map (Automatic.Poly.comp poly_pRaw Automatic.Poly.fst) hfilt)

lemma poly_dWRaw : Automatic.Poly dWRaw := by
  unfold dWRaw
  exact Automatic.Poly.comp Automatic.Poly.list_length
    (poly_natBits_comp (poly_natSub_comp poly_pRaw (Automatic.Poly.const 1)))

lemma poly_labWRaw : Automatic.Poly labWRaw := by
  unfold labWRaw
  exact Automatic.Poly.comp Automatic.Poly.list_length
    (poly_natBits_comp (poly_natSub_comp (poly_natMul_comp poly_qRaw poly_qRaw) (Automatic.Poly.const 1)))

lemma poly_expBitsRaw : Automatic.Poly expBitsRaw := by
  unfold expBitsRaw
  exact poly_natBits_comp (poly_natSub_comp poly_qRaw (Automatic.Poly.const 2))

lemma poly_negFRaw : Automatic.Poly negFRaw := by
  unfold negFRaw
  have hfilt : Automatic.Poly (fun xs : List Bool => (List.range xs.length).filter (fun i => decide (i < rRaw xs))) :=
    Automatic.Poly.list_filter (f := fun xs i => decide (i < rRaw xs))
      (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp poly_rRaw Automatic.Poly.fst))
      (poly_list_indices_comp Automatic.Poly.identity)
  have hxs : Automatic.Poly (fun x : List Bool × ℕ => x.1) := Automatic.Poly.fst
  have hj : Automatic.Poly (fun x : List Bool × ℕ => x.2) := Automatic.Poly.snd
  have htok : Automatic.Poly (fun x : List Bool × ℕ => (tokenStarts x.1)[2 + x.2]?.getD 0) :=
    Automatic.Poly.list_getD_comp 0 (Automatic.Poly.comp poly_tokenStarts hxs)
      (poly_natAdd_comp (Automatic.Poly.const 2) hj)
  have hc : Automatic.Poly (fun x : List Bool × ℕ => parseBinFrom x.1 ((tokenStarts x.1)[2 + x.2]?.getD 0)) :=
    poly_parseBinFrom_comp hxs htok
  exact Automatic.Poly.list_map
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hc (Automatic.Poly.const 0))
      (Automatic.Poly.const 0)
      (poly_natSub_comp (Automatic.Poly.comp poly_pRaw hxs) hc))
    hfilt

lemma flatMap_encBin_length_ge (l : List ℕ) (f : ℕ → ℕ) :
    2 * l.length ≤ (l.flatMap (fun j => encBin (f j))).length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, encBin_length]; omega

lemma encData_eq_encBin_p_r (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBin D.p ++ encBin D.r ++ suf := by
  unfold FieldData.encData; simp only [List.append_assoc]; exact ⟨_, rfl⟩

lemma encData_eq_encBinList (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBinList ([D.p, D.r] ++ (List.range (D.r + 1)).map fun j => (D.f.coeff j).val) ++ suf := by
  unfold FieldData.encData encBinList
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map, List.append_assoc]
  exact ⟨_, rfl⟩

lemma encData_length_ge_r (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h2 := flatMap_encBin_length_ge (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  simp only [List.length_append, List.length_range] at *; omega

lemma encData_length_ge_p_bits (D : FieldData) : D.p.bits.length ≤ D.encData.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  rw [hsuf, List.length_append, List.length_append, encBin_length]; omega

lemma pRaw_encData (D : FieldData) (k : ℕ) : pRaw (D.encData ++ encNat k) = D.p := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; exact parseBinFrom_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma pEndRaw_encData (D : FieldData) (k : ℕ) : pEndRaw (D.encData ++ encNat k) = 2 * D.p.bits.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pEndRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; simpa using binEndAfter_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma rRaw_encData (D : FieldData) (k : ℕ) : rRaw (D.encData ++ encNat k) = D.r := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold rRaw; rw [pEndRaw_encData]
  have hpre : (encBin D.p).length = 2 * D.p.bits.length + 2 := encBin_length D.p
  have h : D.encData ++ encNat k = encBin D.p ++ encBin D.r ++ (suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h, ← hpre]
  exact parseBinFrom_eq (encBin D.p) D.r (suf ++ encNat k) ⟨D.p.bits.length + 1, by rw [hpre]; omega⟩

lemma qRaw_encData (D : FieldData) (k : ℕ) : qRaw (D.encData ++ encNat k) = D.q := by
  unfold qRaw; rw [rRaw_encData, pRaw_encData, filter_range_lt_eq ((encData_length_ge_r D).trans (by simp))]
  have hrep : (List.range D.r).map (fun _ => D.p) = List.replicate D.r D.p := by
    apply List.ext_getElem <;> simp
  rw [hrep, prodList_replicate]; rfl

lemma dWRaw_encData (D : FieldData) (k : ℕ) : dWRaw (D.encData ++ encNat k) = D.digitW := by
  unfold dWRaw; rw [pRaw_encData]; exact (digitW_eq_bits_length D).symm

lemma labWRaw_encData (D : FieldData) (k : ℕ) : labWRaw (D.encData ++ encNat k) = D.labW := by
  unfold labWRaw; rw [qRaw_encData]
  have hq : 2 ≤ D.q := D.one_lt_q
  have h4 : 4 ≤ D.q * D.q := Nat.mul_le_mul hq hq
  have hle : D.labW ≤ (D.q * D.q - 1).bits.length := by
    unfold FieldData.labW
    rw [Nat.clog_le_iff_le_pow (by decide), sq]
    have hlt := natBits_length_le_iff.mp (le_refl (D.q * D.q - 1).bits.length)
    omega
  have hge : (D.q * D.q - 1).bits.length ≤ D.labW := by
    rw [natBits_length_le_iff]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (D.q ^ 2)
    change D.q ^ 2 ≤ 2 ^ D.labW at hp
    rw [sq] at hp; omega
  omega

lemma expBitsRaw_encData (D : FieldData) (k : ℕ) : expBitsRaw (D.encData ++ encNat k) = (D.q - 2).bits := by
  unfold expBitsRaw; rw [qRaw_encData]

lemma negFRaw_encData (D : FieldData) (k : ℕ) : negFRaw (D.encData ++ encNat k) = negFList D := by
  unfold negFRaw negFList
  rw [rRaw_encData, pRaw_encData, filter_range_lt_eq ((encData_length_ge_r D).trans (by simp))]
  obtain ⟨suf, hsuf⟩ := encData_eq_encBinList D
  have hstr : D.encData ++ encNat k =
      encBinList ([D.p, D.r] ++ (List.range (D.r + 1)).map fun j => (D.f.coeff j).val) ++ (suf ++ encNat k) := by
    rw [hsuf, List.append_assoc]
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    simp only [List.length_map, List.length_range] at hj1
    simp only [List.getElem_map, List.getElem_range]
    rw [hstr]
    have hj_lt : 2 + j < ([D.p, D.r] ++ (List.range (D.r + 1)).map fun i => (D.f.coeff i).val).length := by
      simp; omega
    have hget := parseBinFrom_tokenStarts ([D.p, D.r] ++ (List.range (D.r + 1)).map fun i => (D.f.coeff i).val)
      (suf ++ encNat k) (2 + j) hj_lt
    have hms : ([D.p, D.r] ++ (List.range (D.r + 1)).map fun i => (D.f.coeff i).val)[2 + j] = (D.f.coeff j).val := by
      rw [List.getElem_append_right (by simp)]
      simp [show j < D.r + 1 by omega]
    rw [hms] at hget
    rw [hget]
    have hc_lt : (D.f.coeff j).val < D.p := ZMod.val_lt _
    by_cases hc0 : (D.f.coeff j).val = 0
    · simp [hc0]
    · rw [if_neg hc0, Nat.mod_eq_of_lt (by omega)]

def fuelVec (xs : List Bool) : List ℕ :=
  let a := true :: true :: xs
  let b := a.flatMap fun _ => a
  let c := b.flatMap fun _ => b
  let d := c.flatMap fun _ => c
  d.flatMap fun _ => (List.range 64).flatMap fun _ => (List.range 64).flatMap fun _ => List.range 64

def fuelIdx (xs : List Bool) : List ℕ := List.range (fuelVec xs).length

def fuelTake (fuel : List ℕ) (n : ℕ) : List ℕ := fuel.filter (fun i => decide (i < n))

def encNatFuel (fuel : List ℕ) (n : ℕ) : List Bool := ((fuelTake fuel n).map (fun _ => true)) ++ [false]

def pow2Fuel (fuel : List ℕ) (n : ℕ) : ℕ := ((fuelTake fuel n).map (fun _ => false)).foldl (fun acc _ => 2 * acc) 1

def encRawInstrFuel (fuel : List ℕ) (g : ℕ × ℕ × ℕ) : List Bool :=
  if g.1 = 4 then encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1 ++ encNatFuel fuel g.2.2
  else encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1

def encRawLayerFuel (fuel : List ℕ) (gs : List (ℕ × ℕ × ℕ)) : List Bool :=
  encNatFuel fuel gs.length ++ gs.flatMap (encRawInstrFuel fuel)

lemma flatMap_const_length {α β : Type} (xs : List α) (c : List β) :
    (xs.flatMap (fun _ => c)).length = xs.length * c.length := by
  induction xs with | nil => simp | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]

lemma fuelVec_length (xs : List Bool) :
    (fuelVec xs).length = 262144 * (xs.length + 2) ^ 8 := by
  unfold fuelVec
  simp only [flatMap_const_length, List.length_range, List.length_cons]
  ring

lemma poly_fuelIdx : Automatic.Poly fuelIdx := by
  unfold fuelIdx fuelVec
  have hxs : Automatic.Poly (fun xs : List Bool => true :: true :: xs) :=
    poly_cons_comp (Automatic.Poly.const true) (poly_cons_comp (Automatic.Poly.const true) Automatic.Poly.identity)
  have ha : Automatic.Poly (fun xs : List Bool => (true :: true :: xs).flatMap fun _ => true :: true :: xs) :=
    Automatic.Poly.list_flatMap (poly_comp_fst hxs) hxs
  have hb : Automatic.Poly (fun xs : List Bool =>
      ((true :: true :: xs).flatMap fun _ => true :: true :: xs).flatMap fun _ =>
        (true :: true :: xs).flatMap fun _ => true :: true :: xs) :=
    Automatic.Poly.list_flatMap (poly_comp_fst ha) ha
  have hc : Automatic.Poly (fun xs : List Bool =>
      (((true :: true :: xs).flatMap fun _ => true :: true :: xs).flatMap fun _ =>
        (true :: true :: xs).flatMap fun _ => true :: true :: xs).flatMap fun _ =>
        ((true :: true :: xs).flatMap fun _ => true :: true :: xs).flatMap fun _ =>
          (true :: true :: xs).flatMap fun _ => true :: true :: xs) :=
    Automatic.Poly.list_flatMap (poly_comp_fst hb) hb
  have h64 : Automatic.Poly (fun _ : List Bool => List.range 64) := Automatic.Poly.const (List.range 64)
  have hc2 : Automatic.Poly (fun _ : List Bool => (List.range 64).flatMap fun _ => List.range 64) :=
    Automatic.Poly.list_flatMap (poly_comp_fst h64) h64
  have hc3 : Automatic.Poly (fun _ : List Bool => (List.range 64).flatMap fun _ => (List.range 64).flatMap fun _ => List.range 64) :=
    Automatic.Poly.list_flatMap (poly_comp_fst hc2) h64
  exact poly_list_indices_comp (Automatic.Poly.list_flatMap (poly_comp_fst hc3) hc)

lemma poly_fuelTake : Automatic.Poly (fun p : List ℕ × ℕ => fuelTake p.1 p.2) := by
  unfold fuelTake
  exact Automatic.Poly.list_filter
    (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))
    Automatic.Poly.fst

lemma poly_encNatFuel : Automatic.Poly (fun p : List ℕ × ℕ => encNatFuel p.1 p.2) := by
  unfold encNatFuel
  exact poly_append_comp (Automatic.Poly.list_map (Automatic.Poly.const true) poly_fuelTake) (Automatic.Poly.const [false])

lemma poly_encNatFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) : Automatic.Poly (fun x => encNatFuel (fuel x) (n x)) := by
  rcases hf with ⟨Pf⟩; rcases hn with ⟨Pn⟩; rcases poly_encNatFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pn).comp Pe).congr _ (fun _ => rfl)⟩

lemma poly_pow2Fuel : Automatic.Poly (fun p : List ℕ × ℕ => pow2Fuel p.1 p.2) := by
  have hop : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1) :=
    poly_natMul_comp (Automatic.Poly.const 2) Automatic.Poly.fst
  have hfold : Automatic.Poly (fun x : List Bool × ℕ => x.1.foldl (fun acc _ => 2 * acc) x.2) := by
    rcases hop with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop false 1 fun acc a => ?_⟩
    have hle : (2 * acc).bits.length ≤ acc.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have h := natBits_length_le_iff.mp (le_refl acc.bits.length); omega
    exact hle.trans (by change _ ≤ acc.bits.length + 1 * (2 * (encodeBool a).length + 1); omega)
  have hf1 : Automatic.Poly (fun p : List ℕ × ℕ => (fuelTake p.1 p.2).map (fun _ => false)) :=
    Automatic.Poly.list_map (Automatic.Poly.const false) poly_fuelTake
  have h1 : Automatic.Poly (fun _ : List ℕ × ℕ => (1 : ℕ)) := Automatic.Poly.const 1
  rcases hf1 with ⟨Pf⟩; rcases h1 with ⟨P1⟩; rcases hfold with ⟨Pfold⟩
  exact ⟨((Pf.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

lemma poly_pow2Fuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) : Automatic.Poly (fun x => pow2Fuel (fuel x) (n x)) := by
  rcases hf with ⟨Pf⟩; rcases hn with ⟨Pn⟩; rcases poly_pow2Fuel with ⟨Pp⟩
  exact ⟨((Pf.fanout Pn).comp Pp).congr _ (fun _ => rfl)⟩

lemma poly_encRawInstrFuel : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => encRawInstrFuel p.1 p.2) := by
  unfold encRawInstrFuel
  have hF : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.1) := Automatic.Poly.fst
  have hg1 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hg21 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hg22 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have h12 := poly_append_comp (poly_encNatFuel_comp hF hg1) (poly_encNatFuel_comp hF hg21)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg1 (Automatic.Poly.const 4))
    (poly_append_comp h12 (poly_encNatFuel_comp hF hg22)) h12

lemma poly_encRawLayerFuel : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => encRawLayerFuel p.1 p.2) := by
  unfold encRawLayerFuel
  have hF : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.1) := Automatic.Poly.fst
  have hgs : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2) := Automatic.Poly.snd
  have hlen : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2.length) :=
    Automatic.Poly.comp Automatic.Poly.list_length hgs
  have hmap : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2.flatMap (encRawInstrFuel p.1)) :=
    Automatic.Poly.list_flatMap
      (Automatic.Poly.comp poly_encRawInstrFuel
        (Automatic.Poly.pair (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd))
      hgs
  exact poly_append_comp (poly_encNatFuel_comp hF hlen) hmap

lemma poly_encRawLayerFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ}
    {gs : α → List (ℕ × ℕ × ℕ)} (hf : Automatic.Poly fuel) (hgs : Automatic.Poly gs) :
    Automatic.Poly (fun x => encRawLayerFuel (fuel x) (gs x)) := by
  rcases hf with ⟨Pf⟩; rcases hgs with ⟨Pgs⟩; rcases poly_encRawLayerFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pgs).comp Pe).congr _ (fun _ => rfl)⟩

lemma encNatFuel_eq {F n : ℕ} (hn : n ≤ F) : encNatFuel (List.range F) n = encNat n := by
  unfold encNatFuel fuelTake encNat
  rw [filter_range_lt_eq hn]
  have hrep : (List.range n).map (fun _ => true) = List.replicate n true := by apply List.ext_getElem <;> simp
  rw [hrep]

lemma pow2Fuel_eq {F n : ℕ} (hn : n ≤ F) : pow2Fuel (List.range F) n = 2 ^ n := by
  unfold pow2Fuel fuelTake
  rw [filter_range_lt_eq hn]
  have h : ∀ acc, ((List.range n).map (fun _ => false)).foldl (fun a _ => 2 * a) acc = acc * 2 ^ n := by
    intro acc; induction n generalizing acc with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega), pow_succ]; ring
  simpa using h 1

def toRawInstr {n : ℕ} : Instr n → ℕ × ℕ × ℕ
  | .h i => (0, i.val, 0)
  | .s i => (1, i.val, 0)
  | .t i => (2, i.val, 0)
  | .x i => (3, i.val, 0)
  | .cnot i j _ => (4, i.val, j.val)

lemma encRawInstrFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (g : Instr m) :
    encRawInstrFuel (List.range F) (toRawInstr g) = encInstr g := by
  cases g with
  | h i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 0 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | s i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 1 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | t i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 2 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | x i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 3 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | cnot i j _ => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq h4, encNatFuel_eq (by omega : i.val ≤ F), encNatFuel_eq (by omega : j.val ≤ F)]

lemma encRawLayerFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (c : List (Instr m)) (hc : c.length ≤ F) :
    encRawLayerFuel (List.range F) (c.map toRawInstr) = encLayer c := by
  unfold encRawLayerFuel encLayer encStr
  simp only [List.length_map]; rw [encNatFuel_eq hc, List.flatMap_map]; congr 1
  induction c with
  | nil => rfl
  | cons g gs ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, encRawInstrFuel_eq h4 hm g, ih (by simp at hc; omega)]

def rawCcx3 : List (ℕ × ℕ × ℕ) :=
  [(0, 2, 0), (4, 1, 2), (1, 2, 0), (1, 2, 0), (1, 2, 0), (2, 2, 0),
   (4, 0, 2), (2, 2, 0), (4, 1, 2), (1, 2, 0), (1, 2, 0), (1, 2, 0),
   (2, 2, 0), (4, 0, 2), (2, 2, 0), (0, 2, 0), (2, 1, 0), (4, 0, 1),
   (2, 0, 0), (1, 1, 0), (1, 1, 0), (1, 1, 0), (2, 1, 0), (4, 0, 1)]

def rawCcx (a b c : ℕ) : List (ℕ × ℕ × ℕ) :=
  rawCcx3.map (fun g =>
    (g.1, if g.2.1 = 0 then a else if g.2.1 = 1 then b else c,
     if g.1 = 4 then (if g.2.2 = 0 then a else if g.2.2 = 1 then b else c) else 0))

lemma poly_rawCcx_pair : Automatic.Poly (fun p : ℕ × ℕ × ℕ => rawCcx p.1 p.2.1 p.2.2) := by
  unfold rawCcx
  have ha : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst
  have hb : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst)
  have hc : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst)
  have hg1 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hg21 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hg22 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hs1 := Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg21 (Automatic.Poly.const 0)) ha
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg21 (Automatic.Poly.const 1)) hb hc)
  have hs2 := Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg1 (Automatic.Poly.const 4))
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg22 (Automatic.Poly.const 0)) ha
      (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg22 (Automatic.Poly.const 1)) hb hc))
    (Automatic.Poly.const 0)
  exact Automatic.Poly.list_map (Automatic.Poly.pair hg1 (Automatic.Poly.pair hs1 hs2)) (Automatic.Poly.const rawCcx3)

lemma poly_rawCcx_comp {α : Type} [Automatic.Coding α] {a b c : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => rawCcx (a x) (b x) (c x)) := by
  rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩; rcases hc with ⟨Pc⟩; rcases poly_rawCcx_pair with ⟨Pr⟩
  exact ⟨((Pa.fanout (Pb.fanout Pc)).comp Pr).congr _ (fun _ => rfl)⟩

def rawExpandOp (op : Op) : List (ℕ × ℕ × ℕ) :=
  if op.1 = 0 then [(3, op.2.1, 0)]
  else if op.1 = 1 then [(4, op.2.1, op.2.2.1)]
  else if op.1 = 2 then rawCcx op.2.1 op.2.2.1 op.2.2.2
  else []

def rawCompileOps (ops : List Op) : List (ℕ × ℕ × ℕ) := ops.flatMap rawExpandOp

lemma poly_rawExpandOp : Automatic.Poly rawExpandOp := by
  unfold rawExpandOp
  have h0 : Automatic.Poly (fun op : Op => op.1) := Automatic.Poly.fst
  have h1 : Automatic.Poly (fun op : Op => op.2.1) := Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have h2 : Automatic.Poly (fun op : Op => op.2.2.1) := Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have h3 : Automatic.Poly (fun op : Op => op.2.2.2) := Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 0))
    (poly_cons_comp (Automatic.Poly.pair (Automatic.Poly.const 3) (Automatic.Poly.pair h1 (Automatic.Poly.const 0))) (Automatic.Poly.const []))
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 1))
      (poly_cons_comp (Automatic.Poly.pair (Automatic.Poly.const 4) (Automatic.Poly.pair h1 h2)) (Automatic.Poly.const []))
      (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 2))
        (poly_rawCcx_comp h1 h2 h3) (Automatic.Poly.const [])))

lemma poly_rawCompileOps_comp {α : Type} [Automatic.Coding α] {ops : α → List Op} (hops : Automatic.Poly ops) :
    Automatic.Poly (fun x => rawCompileOps (ops x)) := by
  have hraw : Automatic.Poly rawCompileOps :=
    Automatic.Poly.list_flatMap (Automatic.Poly.comp poly_rawExpandOp Automatic.Poly.snd) Automatic.Poly.identity
  rcases hops with ⟨Po⟩; rcases hraw with ⟨Pc⟩
  exact ⟨(Po.comp Pc).congr _ (fun _ => rfl)⟩

lemma expandOp_toRawInstr {W : ℕ} (op : Op) (hv : ValidOp W op) :
    (expandOp W op).map toRawInstr = rawExpandOp op := by
  by_cases h0 : op.1 = 0
  · have hlt : op.2.1 < W := by simpa [ValidOp, h0] using hv
    simp [expandOp, rawExpandOp, h0, hlt, toRawInstr]
  · by_cases h1 : op.1 = 1
    · rcases hv with ⟨h0', _⟩ | ⟨_, ha, hb, hne⟩ | ⟨h2', _⟩
      · exact absurd h0' h0
      · simp [expandOp, rawExpandOp, h0, h1, ha, hb, hne, toRawInstr]
      · omega
    · rcases hv with ⟨h0', _⟩ | ⟨h1', _⟩ | ⟨h2, ha, hb, hc, h12, h13, h23⟩
      · exact absurd h0' h0
      · exact absurd h1' h1
      · simp [expandOp, rawExpandOp, h0, h1, h2, ha, hb, hc, h12, h13, h23,
          mapCirc, ccx3, ccx3Mid, tdg, rawCcx, rawCcx3, wire3, toRawInstr, mapInstr]
        repeat (first | exact rfl | constructor)

lemma compileOps_toRawInstr {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op) :
    (compileOps W ops).map toRawInstr = rawCompileOps ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp only [compileOps, rawCompileOps, List.flatMap_cons, List.map_append]
    dsimp only [compileOps] at ih
    rw [expandOp_toRawInstr op (hv op List.mem_cons_self),
      ih (fun g hg => hv g (List.mem_cons_of_mem op hg))]
    rfl

-- Poly combinators directly on Op builders

lemma poly_rangeFuel_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) : Automatic.Poly (fun x => rangeFuel (fuel x) (n x)) :=
  Automatic.Poly.list_filter (f := fun x i => decide (i < n x))
    (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (poly_comp_fst hn)) hf

lemma poly_opX_comp {α : Type} [Automatic.Coding α] {i : α → ℕ} (hi : Automatic.Poly i) :
    Automatic.Poly (fun x => opX (i x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 0)
    (Automatic.Poly.pair hi (Automatic.Poly.pair (Automatic.Poly.const 0) (Automatic.Poly.const 0)))

lemma poly_opCnot_comp {α : Type} [Automatic.Coding α] {c t : α → ℕ} (hc : Automatic.Poly c) (ht : Automatic.Poly t) :
    Automatic.Poly (fun x => opCnot (c x) (t x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 1)
    (Automatic.Poly.pair hc (Automatic.Poly.pair ht (Automatic.Poly.const 0)))

lemma poly_opCcx_comp {α : Type} [Automatic.Coding α] {a b c : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => opCcx (a x) (b x) (c x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 2) (Automatic.Poly.pair ha (Automatic.Poly.pair hb hc))

lemma poly_cnotCopyOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {src dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hs : Automatic.Poly src) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => cnotCopyOps (fuel x) (src x) (dst x) (len x)) :=
  Automatic.Poly.list_map
    (poly_opCnot_comp (poly_natAdd_comp (poly_comp_fst hs) Automatic.Poly.snd)
      (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (poly_rangeFuel_comp hf hl)

lemma poly_ctrlCopyOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {ctrl src dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hc : Automatic.Poly ctrl) (hs : Automatic.Poly src) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => ctrlCopyOps (fuel x) (ctrl x) (src x) (dst x) (len x)) :=
  Automatic.Poly.list_map
    (poly_opCcx_comp (poly_comp_fst hc)
      (poly_natAdd_comp (poly_comp_fst hs) Automatic.Poly.snd)
      (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (poly_rangeFuel_comp hf hl)

lemma poly_ctrlCopyInvOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {ctrl src dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hc : Automatic.Poly ctrl) (hs : Automatic.Poly src) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => ctrlCopyInvOps (fuel x) (ctrl x) (src x) (dst x) (len x)) :=
  poly_append_comp (poly_cons_comp (poly_opX_comp hc) (poly_ctrlCopyOps_comp hf hc hs hd hl))
    (poly_cons_comp (poly_opX_comp hc) (Automatic.Poly.const []))

lemma poly_swapRangeOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {a b len : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => swapRangeOps (fuel x) (a x) (b x) (len x)) := by
  have hai : Automatic.Poly (fun p : α × ℕ => a p.1 + p.2) := poly_natAdd_comp (poly_comp_fst ha) Automatic.Poly.snd
  have hbi : Automatic.Poly (fun p : α × ℕ => b p.1 + p.2) := poly_natAdd_comp (poly_comp_fst hb) Automatic.Poly.snd
  exact Automatic.Poly.list_flatMap
    (poly_cons_comp (poly_opCnot_comp hai hbi)
      (poly_cons_comp (poly_opCnot_comp hbi hai)
        (poly_cons_comp (poly_opCnot_comp hai hbi) (Automatic.Poly.const []))))
    (poly_rangeFuel_comp hf hl)

lemma poly_initConstOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {dst val len : α → ℕ}
    (hf : Automatic.Poly fuel) (hd : Automatic.Poly dst) (hv : Automatic.Poly val) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => initConstOps (fuel x) (dst x) (val x) (len x)) :=
  Automatic.Poly.list_map
    (poly_opX_comp (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (Automatic.Poly.list_filter (f := fun x i => (val x).bits[i]?.getD false)
      (Automatic.Poly.list_getD_comp false (poly_natBits_comp (poly_comp_fst hv)) Automatic.Poly.snd)
      (poly_rangeFuel_comp hf hl))

lemma poly_flipRangeOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => flipRangeOps (fuel x) (dst x) (len x)) :=
  Automatic.Poly.list_map
    (poly_opX_comp (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (poly_rangeFuel_comp hf hl)

lemma poly_rippleAddOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {a b d c len : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly a) (hb : Automatic.Poly b)
    (hd : Automatic.Poly d) (hc : Automatic.Poly c) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => rippleAddOps (fuel x) (a x) (b x) (d x) (c x) (len x)) := by
  have hai : Automatic.Poly (fun p : α × ℕ => a p.1 + p.2) := poly_natAdd_comp (poly_comp_fst ha) Automatic.Poly.snd
  have hbi : Automatic.Poly (fun p : α × ℕ => b p.1 + p.2) := poly_natAdd_comp (poly_comp_fst hb) Automatic.Poly.snd
  have hdi : Automatic.Poly (fun p : α × ℕ => d p.1 + p.2) := poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd
  have hci : Automatic.Poly (fun p : α × ℕ => c p.1 + p.2) := poly_natAdd_comp (poly_comp_fst hc) Automatic.Poly.snd
  have hci1 : Automatic.Poly (fun p : α × ℕ => c p.1 + p.2 + 1) := poly_natAdd_comp hci (Automatic.Poly.const 1)
  exact Automatic.Poly.list_flatMap
    (poly_cons_comp (poly_opCnot_comp hai hdi)
      (poly_cons_comp (poly_opCnot_comp hbi hdi)
        (poly_cons_comp (poly_opCcx_comp hai hbi hci1)
          (poly_cons_comp (poly_opCcx_comp hdi hci hci1)
            (poly_cons_comp (poly_opCnot_comp hci hdi) (Automatic.Poly.const []))))))
    (poly_rangeFuel_comp hf hl)

lemma poly_modReduceOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {xDst sOff scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hx : Automatic.Poly xDst) (hs : Automatic.Poly sOff)
    (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modReduceOps (fuel x) (xDst x) (sOff x) (scr x) (K x) (L x)) := by
  have hcomp : Automatic.Poly (fun x => modReduceComp (fuel x) (sOff x) (scr x) (K x) (L x)) :=
    poly_append_comp (poly_initConstOps_comp hf hscr hK hL)
      (poly_rippleAddOps_comp hf hs hscr (poly_natAdd_comp hscr hL) (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hL)) hL)
  have hcopy : Automatic.Poly (fun x => modReduceCopy (fuel x) (xDst x) (sOff x) (scr x) (L x)) :=
    poly_append_comp
      (poly_ctrlCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hL)) (poly_natAdd_comp hscr hL) hx hL)
      (poly_ctrlCopyInvOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hL)) hs hx hL)
  exact poly_append_comp (poly_append_comp hcomp hcopy) (poly_listReverse_comp hcomp)

lemma poly_modAddOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {aOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modAddOps (fuel x) (aOff x) (bOff x) (dst x) (scr x) (K x) (L x)) := by
  have hcomp := poly_rippleAddOps_comp hf ha hb hscr (poly_natAdd_comp hscr hL) hL
  have hcopy := poly_modReduceOps_comp hf hd hscr
    (poly_natAdd_comp hscr (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 2) hL) (Automatic.Poly.const 1))) hK hL
  exact poly_append_comp (poly_append_comp hcomp hcopy) (poly_listReverse_comp hcomp)

lemma poly_modSubOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {aOff bOff dst scr M K L : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hM : Automatic.Poly M) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modSubOps (fuel x) (aOff x) (bOff x) (dst x) (scr x) (M x) (K x) (L x)) := by
  have hs31 : Automatic.Poly (fun x => scr x + 3 * L x + 1) :=
    poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hL)) (Automatic.Poly.const 1)
  have hs51 : Automatic.Poly (fun x => scr x + 5 * L x + 1) :=
    poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 5) hL)) (Automatic.Poly.const 1)
  have hcomp := poly_append_comp
    (poly_append_comp
      (poly_append_comp
        (poly_append_comp
          (poly_append_comp (poly_initConstOps_comp hf hscr hM hL)
            (poly_rippleAddOps_comp hf hscr ha (poly_natAdd_comp hscr hL) (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hL)) hL))
          (poly_cnotCopyOps_comp hf hb hs31 hL))
        (poly_flipRangeOps_comp hf hs31 hL))
      (poly_cons_comp (poly_opX_comp hs51) (Automatic.Poly.const [])))
    (poly_rippleAddOps_comp hf (poly_natAdd_comp hscr hL) hs31
      (poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 4) hL)) (Automatic.Poly.const 1)) hs51 hL)
  have hred := poly_modReduceOps_comp hf hd
    (poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 4) hL)) (Automatic.Poly.const 1))
    (poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 6) hL)) (Automatic.Poly.const 2)) hK hL
  exact poly_append_comp (poly_append_comp hcomp hred) (poly_listReverse_comp hcomp)

def allZeroInnerRaw (ws : List ℕ) (accStart : ℕ) : List Op :=
  if ws.length = 0 then []
  else
    ws.map opX ++ [opCnot (ws.head?.getD 0) accStart] ++
    ((List.range ws.length).filter (fun i => decide (1 ≤ i))).map
      (fun i => opCcx (accStart + (i - 1)) (ws[i]?.getD 0) (accStart + i))

def allZeroFlagOpsRaw (ws : List ℕ) (accStart flag : ℕ) : List Op :=
  if ws.length = 0 then [opX flag]
  else
    let comp := allZeroInnerRaw ws accStart
    comp ++ [opCnot (accStart + (ws.length - 1)) flag] ++ comp.reverse

lemma allZeroLoop_eq_range (accStart idx : ℕ) (rest : List ℕ) :
    allZeroLoop accStart idx rest =
      (List.range rest.length).map (fun j => opCcx (accStart + idx + j) (rest[j]?.getD 0) (accStart + idx + j + 1)) := by
  induction rest generalizing idx with
  | nil => rfl
  | cons w ws ih =>
    simp only [allZeroLoop, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    rw [ih (idx + 1)]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_def, Nat.succ_eq_add_one, List.getElem?_cons_succ, show accStart + (idx + 1) + j = accStart + idx + (j + 1) by omega]

lemma allZeroFlagOpsRaw_eq (ws : List ℕ) (accStart flag : ℕ) :
    allZeroFlagOpsRaw ws accStart flag = allZeroFlagOps ws accStart flag := by
  cases ws with
  | nil => simp [allZeroFlagOpsRaw, allZeroFlagOps]
  | cons w rest =>
    have hcomp : allZeroInnerRaw (w :: rest) accStart = allZeroInner (w :: rest) accStart := by
      unfold allZeroInnerRaw allZeroInner
      rw [if_neg (by simp)]
      congr 1
      have hr : (List.range (rest.length + 1)).filter (fun i => decide (1 ≤ i)) =
          (List.range rest.length).map (· + 1) := by
        rw [List.range_succ_eq_map, List.filter_cons]
        simp only [decide_eq_false (by omega : ¬ 1 ≤ 0), Bool.false_eq_true, ↓reduceIte, List.filter_map,
          Function.comp_def]
        have htr : (List.range rest.length).filter (fun i => decide (1 ≤ i + 1)) = List.range rest.length := by
          rw [List.filter_eq_self]; intro i _; simp
        rw [htr]
      rw [List.length_cons, hr, List.map_map, allZeroLoop_eq_range accStart 0 rest]
      refine List.map_congr_left fun j _ => ?_
      simp [Function.comp, Nat.add_assoc]
    simp only [allZeroFlagOpsRaw, allZeroFlagOps, List.length_cons, Nat.succ_ne_zero, ↓reduceIte, hcomp]
    simp

lemma poly_allZeroFlagOpsRaw_comp {α : Type} [Automatic.Coding α] [Inhabited α] {ws : α → List ℕ} {accStart flag : α → ℕ}
    (hws : Automatic.Poly ws) (hacc : Automatic.Poly accStart) (hflag : Automatic.Poly flag) :
    Automatic.Poly (fun x => allZeroFlagOpsRaw (ws x) (accStart x) (flag x)) := by
  have hlen : Automatic.Poly (fun x => (ws x).length) := Automatic.Poly.comp Automatic.Poly.list_length hws
  have hmapX : Automatic.Poly (fun x => (ws x).map opX) :=
    Automatic.Poly.list_map (poly_opX_comp Automatic.Poly.snd) hws
  have hhead : Automatic.Poly (fun x => (ws x).head?.getD 0) :=
    Automatic.Poly.list_head_comp 0 hws
  have hloop : Automatic.Poly (fun x => ((List.range (ws x).length).filter (fun i => decide (1 ≤ i))).map
      (fun i => opCcx (accStart x + (i - 1)) ((ws x)[i]?.getD 0) (accStart x + i))) :=
    Automatic.Poly.list_map
      (poly_opCcx_comp
        (poly_natAdd_comp (poly_comp_fst hacc) (poly_natSub_comp Automatic.Poly.snd (Automatic.Poly.const 1)))
        (Automatic.Poly.list_getD_comp 0 (poly_comp_fst hws) Automatic.Poly.snd)
        (poly_natAdd_comp (poly_comp_fst hacc) Automatic.Poly.snd))
      (Automatic.Poly.list_filter (f := fun _ i => decide (1 ≤ i))
        (Automatic.Poly.nat_le_comp (Automatic.Poly.const 1) Automatic.Poly.snd)
        (poly_list_indices_comp hws))
  have hinner : Automatic.Poly (fun x => allZeroInnerRaw (ws x) (accStart x)) :=
    Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hlen (Automatic.Poly.const 0))
      (Automatic.Poly.const [])
      (poly_append_comp (poly_append_comp hmapX (poly_cons_comp (poly_opCnot_comp hhead hacc) (Automatic.Poly.const []))) hloop)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hlen (Automatic.Poly.const 0))
    (poly_cons_comp (poly_opX_comp hflag) (Automatic.Poly.const []))
    (poly_append_comp
      (poly_append_comp hinner
        (poly_cons_comp
          (poly_opCnot_comp (poly_natAdd_comp hacc (poly_natSub_comp hlen (Automatic.Poly.const 1))) hflag)
          (Automatic.Poly.const [])))
      (poly_listReverse_comp hinner))

lemma poly_allZeroFlagOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {ws : α → List ℕ} {accStart flag : α → ℕ}
    (hws : Automatic.Poly ws) (hacc : Automatic.Poly accStart) (hflag : Automatic.Poly flag) :
    Automatic.Poly (fun x => allZeroFlagOps (ws x) (accStart x) (flag x)) := by
  rcases poly_allZeroFlagOpsRaw_comp hws hacc hflag with ⟨P⟩
  exact ⟨P.congr _ fun x => allZeroFlagOpsRaw_eq (ws x) (accStart x) (flag x)⟩

lemma poly_muxCopyOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {ctrl aOff bOff dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hc : Automatic.Poly ctrl) (ha : Automatic.Poly aOff)
    (hb : Automatic.Poly bOff) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => muxCopyOps (fuel x) (ctrl x) (aOff x) (bOff x) (dst x) (len x)) :=
  poly_append_comp
    (poly_append_comp
      (poly_append_comp (poly_ctrlCopyOps_comp hf hc ha hd hl) (poly_cons_comp (poly_opX_comp hc) (Automatic.Poly.const [])))
      (poly_ctrlCopyOps_comp hf hc hb hd hl))
    (poly_cons_comp (poly_opX_comp hc) (Automatic.Poly.const []))

lemma poly_modMulPOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {aOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modMulPOps (fuel x) (aOff x) (bOff x) (dst x) (scr x) (K x) (L x)) := by
  have hf' : Automatic.Poly (fun p : α × ℕ => fuel p.1) := poly_comp_fst hf
  have ha' : Automatic.Poly (fun p : α × ℕ => aOff p.1) := poly_comp_fst ha
  have hs' : Automatic.Poly (fun p : α × ℕ => scr p.1) := poly_comp_fst hscr
  have hK' : Automatic.Poly (fun p : α × ℕ => K p.1) := poly_comp_fst hK
  have hL' : Automatic.Poly (fun p : α × ℕ => L p.1) := poly_comp_fst hL
  have hj : Automatic.Poly (fun p : α × ℕ => p.2) := Automatic.Poly.snd
  have hjL := poly_natMul_comp hj hL'
  have hj1L := poly_natMul_comp (poly_natAdd_comp hj (Automatic.Poly.const 1)) hL'
  have hacc := poly_natAdd_comp hs' hjL
  have hacc1 := poly_natAdd_comp hs' hj1L
  have hdblBase := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp hL' (Automatic.Poly.const 1)) hL')
  have hdbl := poly_natAdd_comp hdblBase hjL
  have hdbl1 := poly_natAdd_comp hdblBase hj1L
  have hsum := poly_natAdd_comp (poly_natAdd_comp hs' (poly_natMul_comp (poly_natMul_comp (Automatic.Poly.const 2) (poly_natAdd_comp hL' (Automatic.Poly.const 1))) hL')) hjL
  have htmp := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 3) hL') (Automatic.Poly.const 2)) hL')
  have hmScr := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 3) hL') (Automatic.Poly.const 3)) hL')
  have hstep : Automatic.Poly (fun p : α × ℕ => modMulStepOps (fuel p.1) (aOff p.1) (scr p.1) (K p.1) (L p.1) p.2) :=
    poly_append_comp
      (poly_append_comp
        (poly_append_comp
          (poly_append_comp (poly_modAddOps_comp hf' hacc hdbl hsum hmScr hK' hL')
            (poly_muxCopyOps_comp hf' (poly_natAdd_comp ha' hj) hsum hacc hacc1 hL'))
          (poly_cnotCopyOps_comp hf' hdbl htmp hL'))
        (poly_modAddOps_comp hf' hdbl htmp hdbl1 hmScr hK' hL'))
      (poly_cnotCopyOps_comp hf' hdbl htmp hL')
  have hcomp : Automatic.Poly (fun x => modMulPComp (fuel x) (aOff x) (bOff x) (scr x) (K x) (L x)) :=
    poly_append_comp
      (poly_cnotCopyOps_comp hf hb (poly_natAdd_comp hscr (poly_natMul_comp (poly_natAdd_comp hL (Automatic.Poly.const 1)) hL)) hL)
      (Automatic.Poly.list_flatMap hstep (poly_rangeFuel_comp hf hL))
  exact poly_append_comp
    (poly_append_comp hcomp (poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp hL hL)) hd hL))
    (poly_listReverse_comp hcomp)

lemma poly_fqAddOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {r aOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqAddOps (fuel x) (r x) (aOff x) (bOff x) (dst x) (scr x) (K x) (L x)) :=
  Automatic.Poly.list_flatMap
    (poly_modAddOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst ha) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hb) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hd) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_comp_fst hscr) (poly_comp_fst hK) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)

lemma poly_fqSubOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {r aOff bOff dst scr M K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hM : Automatic.Poly M) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqSubOps (fuel x) (r x) (aOff x) (bOff x) (dst x) (scr x) (M x) (K x) (L x)) :=
  Automatic.Poly.list_flatMap
    (poly_modSubOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst ha) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hb) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hd) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_comp_fst hscr) (poly_comp_fst hM) (poly_comp_fst hK) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)

lemma poly_fqScalarMulOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {r cOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (hc : Automatic.Poly cOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqScalarMulOps (fuel x) (r x) (cOff x) (bOff x) (dst x) (scr x) (K x) (L x)) :=
  Automatic.Poly.list_flatMap
    (poly_modMulPOps_comp (poly_comp_fst hf) (poly_comp_fst hc)
      (poly_natAdd_comp (poly_comp_fst hb) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hd) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_comp_fst hscr) (poly_comp_fst hK) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)

lemma poly_fqMulXOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {negF : α → List ℕ}
    {r xOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF) (hr : Automatic.Poly r) (hx : Automatic.Poly xOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqMulXOps (fuel x) (negF x) (r x) (xOff x) (dst x) (scr x) (K x) (L x)) := by
  have hR := poly_natMul_comp hr hL
  have hp1 := Automatic.Poly.list_flatMap
    (f := fun x j => initConstOps (fuel x) (scr x + j * L x) ((negF x)[j]?.getD 0) (L x))
    (poly_initConstOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst hscr) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (Automatic.Poly.list_getD_comp 0 (poly_comp_fst hnf) Automatic.Poly.snd)
      (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)
  have hp2 := poly_fqScalarMulOps_comp hf hr
    (poly_natAdd_comp hx (poly_natMul_comp (poly_natSub_comp hr (Automatic.Poly.const 1)) hL))
    hscr (poly_natAdd_comp hscr hR) (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hR)) hK hL
  have hp3 := poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr hR) (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hR)) hL
  have hp4 := Automatic.Poly.list_flatMap
    (f := fun x j => modAddOps (fuel x) (xOff x + j * L x) (scr x + (r x * L x) + (j + 1) * L x)
      (scr x + 2 * (r x * L x) + (j + 1) * L x) (scr x + 3 * (r x * L x)) (K x) (L x))
    (poly_modAddOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst hx) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_natAdd_comp (poly_comp_fst hscr) (poly_comp_fst hR))
        (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_natAdd_comp (poly_comp_fst hscr) (poly_natMul_comp (Automatic.Poly.const 2) (poly_comp_fst hR)))
        (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hscr) (poly_natMul_comp (Automatic.Poly.const 3) (poly_comp_fst hR)))
      (poly_comp_fst hK) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf (poly_natSub_comp hr (Automatic.Poly.const 1)))
  have hcomp := poly_append_comp (poly_append_comp (poly_append_comp hp1 hp2) hp3) hp4
  exact poly_append_comp
    (poly_append_comp hcomp (poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hR)) hd hR))
    (poly_listReverse_comp hcomp)

lemma poly_fqMulOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {negF : α → List ℕ}
    {r aOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF) (hr : Automatic.Poly r) (ha : Automatic.Poly aOff)
    (hb : Automatic.Poly bOff) (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqMulOps (fuel x) (negF x) (r x) (aOff x) (bOff x) (dst x) (scr x) (K x) (L x)) := by
  have hR := poly_natMul_comp hr hL
  have hR' := poly_comp_fst (β := ℕ) hR
  have hs' := poly_comp_fst (β := ℕ) hscr
  have hacc := poly_natAdd_comp hs' (poly_natMul_comp Automatic.Poly.snd hR')
  have hacc1 := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) hR')
  have hshift := poly_natAdd_comp
    (poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp (poly_comp_fst hr) (Automatic.Poly.const 1)) hR'))
    (poly_natMul_comp Automatic.Poly.snd hR')
  have hterm := poly_natAdd_comp
    (poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 2) (poly_comp_fst hr)) (Automatic.Poly.const 1)) hR'))
    (poly_natMul_comp Automatic.Poly.snd hR')
  have hsub := poly_natAdd_comp hs'
    (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 3) (poly_comp_fst hr)) (Automatic.Poly.const 1)) hR')
  have hstep := poly_append_comp
    (poly_append_comp
      (poly_fqMulXOps_comp (poly_comp_fst hf) (poly_comp_fst hnf) (poly_comp_fst hr) hacc hshift hsub (poly_comp_fst hK) (poly_comp_fst hL))
      (poly_fqScalarMulOps_comp (poly_comp_fst hf) (poly_comp_fst hr)
        (poly_natAdd_comp (poly_comp_fst ha)
          (poly_natMul_comp (poly_natSub_comp (poly_natSub_comp (poly_comp_fst hr) (Automatic.Poly.const 1)) Automatic.Poly.snd) (poly_comp_fst hL)))
        (poly_comp_fst hb) hterm hsub (poly_comp_fst hK) (poly_comp_fst hL)))
    (poly_fqAddOps_comp (poly_comp_fst hf) (poly_comp_fst hr) hshift hterm hacc1 hsub (poly_comp_fst hK) (poly_comp_fst hL))
  have hcomp := Automatic.Poly.list_flatMap
    (f := fun x k =>
      fqMulXOps (fuel x) (negF x) (r x) (scr x + k * (r x * L x)) (scr x + (r x + 1) * (r x * L x) + k * (r x * L x))
        (scr x + (3 * r x + 1) * (r x * L x)) (K x) (L x) ++
      fqScalarMulOps (fuel x) (r x) (aOff x + (r x - 1 - k) * L x) (bOff x)
        (scr x + (2 * r x + 1) * (r x * L x) + k * (r x * L x)) (scr x + (3 * r x + 1) * (r x * L x)) (K x) (L x) ++
      fqAddOps (fuel x) (r x) (scr x + (r x + 1) * (r x * L x) + k * (r x * L x))
        (scr x + (2 * r x + 1) * (r x * L x) + k * (r x * L x)) (scr x + (k + 1) * (r x * L x))
        (scr x + (3 * r x + 1) * (r x * L x)) (K x) (L x))
    hstep (poly_rangeFuel_comp hf hr)
  exact poly_append_comp (poly_append_comp hcomp (poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp hr hR)) hd hR))
    (poly_listReverse_comp hcomp)

lemma poly_fqPowOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {negF : α → List ℕ}
    {expBits : α → List Bool} {r xOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF) (he : Automatic.Poly expBits)
    (hr : Automatic.Poly r) (hx : Automatic.Poly xOff) (hd : Automatic.Poly dst)
    (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqPowOps (fuel x) (negF x) (expBits x) (r x) (xOff x) (dst x) (scr x) (K x) (L x)) := by
  have hR := poly_natMul_comp hr hL
  have hE : Automatic.Poly (fun x => (expBits x).length) := Automatic.Poly.comp Automatic.Poly.list_length he
  have hR' := poly_comp_fst (β := ℕ) hR
  have hE' := poly_comp_fst (β := ℕ) hE
  have hs' := poly_comp_fst (β := ℕ) hscr
  have hsq := poly_natAdd_comp hs' (poly_natMul_comp Automatic.Poly.snd hR')
  have hsq1 := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) hR')
  have hres := poly_natAdd_comp (poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp hE' (Automatic.Poly.const 1)) hR')) (poly_natMul_comp Automatic.Poly.snd hR')
  have hres1 := poly_natAdd_comp (poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp hE' (Automatic.Poly.const 1)) hR')) (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) hR')
  have hsub := poly_natAdd_comp hs' (poly_natMul_comp (poly_natMul_comp (Automatic.Poly.const 2) (poly_natAdd_comp hE' (Automatic.Poly.const 1))) hR')
  have hbit := Automatic.Poly.list_getD_comp false (poly_comp_fst he) Automatic.Poly.snd
  have hstep := poly_append_comp
    (poly_fqMulOps_comp (poly_comp_fst hf) (poly_comp_fst hnf) (poly_comp_fst hr) hsq hsq hsq1 hsub (poly_comp_fst hK) (poly_comp_fst hL))
    (Automatic.Poly.ite hbit
      (poly_fqMulOps_comp (poly_comp_fst hf) (poly_comp_fst hnf) (poly_comp_fst hr) hres hsq hres1 hsub (poly_comp_fst hK) (poly_comp_fst hL))
      (poly_cnotCopyOps_comp (poly_comp_fst hf) hres hres1 hR'))
  have hcomp : Automatic.Poly (fun x => fqPowComp (fuel x) (negF x) (expBits x) (r x) (xOff x) (scr x) (K x) (L x)) := poly_append_comp
    (poly_append_comp (poly_cnotCopyOps_comp hf hx hscr hR)
      (poly_cons_comp (poly_opX_comp (poly_natAdd_comp hscr (poly_natMul_comp (poly_natAdd_comp hE (Automatic.Poly.const 1)) hR))) (Automatic.Poly.const [])))
    (Automatic.Poly.list_flatMap
      (f := fun x t =>
        fqMulOps (fuel x) (negF x) (r x) (scr x + t * (r x * L x)) (scr x + t * (r x * L x)) (scr x + (t + 1) * (r x * L x)) (scr x + 2 * ((expBits x).length + 1) * (r x * L x)) (K x) (L x) ++
        (if (expBits x)[t]?.getD false then
          fqMulOps (fuel x) (negF x) (r x) (scr x + ((expBits x).length + 1) * (r x * L x) + t * (r x * L x)) (scr x + t * (r x * L x)) (scr x + ((expBits x).length + 1) * (r x * L x) + (t + 1) * (r x * L x)) (scr x + 2 * ((expBits x).length + 1) * (r x * L x)) (K x) (L x)
         else cnotCopyOps (fuel x) (scr x + ((expBits x).length + 1) * (r x * L x) + t * (r x * L x)) (scr x + ((expBits x).length + 1) * (r x * L x) + (t + 1) * (r x * L x)) (r x * L x)))
      hstep (poly_rangeFuel_comp hf hE))
  exact poly_append_comp
    (poly_append_comp hcomp
      (poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp (poly_natAdd_comp (poly_natAdd_comp hE (Automatic.Poly.const 1)) hE) hR)) hd hR))
    (poly_listReverse_comp hcomp)


end PolyTimeBuilders
end BranchPrinterCoreRL

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open BaseFieldProgramCoreRL BranchOutputRegistersRL BranchPrinterCoreRL
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary Automatic
namespace BranchPrinterDataRL

-- The degree is clipped by input length on malformed descriptions.
def rVec (xs : Str) := (List.range xs.length).filter (fun i=>decide (i < rRaw xs))
def rClip (xs : Str) := (rVec xs).length

def coeffRaw (j : ℕ) (xs : Str) : List ℕ :=
  (rVec xs).map (fun i=>parseBinFrom xs ((tokenStarts xs)[rClip xs+3+j*rClip xs+i]?.getD 0))

lemma poly_rVec : Automatic.Poly rVec := by
  exact Automatic.Poly.list_filter
    (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (poly_comp_fst poly_rRaw))
    (poly_list_indices_comp Automatic.Poly.identity)

lemma poly_rClip : Automatic.Poly rClip := by
  unfold rClip
  exact Automatic.Poly.comp Automatic.Poly.list_length poly_rVec

lemma poly_coeffRaw (j : ℕ) : Automatic.Poly (coeffRaw j) := by
  have hxs : Automatic.Poly (fun x : Str×ℕ=>x.1) := Automatic.Poly.fst
  have hi : Automatic.Poly (fun x : Str×ℕ=>x.2) := Automatic.Poly.snd
  have hr := poly_comp_fst (β:=ℕ) poly_rClip
  have hidx := poly_natAdd_comp (poly_natAdd_comp (poly_natAdd_comp hr (Automatic.Poly.const 3))
    (poly_natMul_comp (Automatic.Poly.const j) hr)) hi
  have htok := Automatic.Poly.list_getD_comp 0 (poly_comp_fst (β:=ℕ) poly_tokenStarts) hidx
  exact Automatic.Poly.list_map (poly_parseBinFrom_comp hxs htok) poly_rVec

lemma rVec_encData (D : FieldData) (k : ℕ) : rVec (D.encData++encNat k)=List.range D.r := by
  unfold rVec
  rw [rRaw_encData,filter_range_lt_eq ((encData_length_ge_r D).trans (by simp))]

lemma rClip_encData (D : FieldData) (k : ℕ) : rClip (D.encData++encNat k)=D.r := by
  simp [rClip,rVec_encData]

def prefixTokens (D : FieldData) :=
  ([D.p,D.r]++(List.range (D.r+1)).map (fun i=>(D.f.coeff i).val)) ++
    (fieldDigits D (D.F.coeff 0)++(fieldDigits D (D.F.coeff 1)++fieldDigits D (D.F.coeff 2)))

lemma encData_prefix (D : FieldData) : ∃ suf,D.encData=encBinList (prefixTokens D)++suf := by
  unfold FieldData.encData encBinList prefixTokens fieldDigits
  have h3 : List.range 3=[0,1,2] := rfl
  simp only [h3,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.flatMap_map,List.append_assoc]
  exact ⟨_,rfl⟩

lemma prefix_get (D : FieldData) (j : ℕ) (hj : j < 3) (i : ℕ) (hi : i < D.r) :
    (prefixTokens D)[D.r+3+j*D.r+i]?=some (D.digit (D.F.coeff j) i) := by
  unfold prefixTokens
  rw [List.getElem?_append_right (by simp <;> omega)]
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range]
  rw [show D.r+3+j*D.r+i-(0+1+1+(D.r+1))=j*D.r+i by omega]
  interval_cases j
  · simp only [Nat.zero_mul,Nat.zero_add]
    rw [List.getElem?_append_left (by simp [fieldDigits] <;> omega)]
    simp [fieldDigits,List.getElem?_range hi]
  · simp only [Nat.one_mul]
    rw [List.getElem?_append_right (by simp [fieldDigits] <;> omega)]
    simp only [fieldDigits,List.length_map,List.length_range,show D.r+i-D.r=i by omega]
    rw [List.getElem?_append_left (by simp <;> omega)]
    simp [List.getElem?_range hi]
  · rw [List.getElem?_append_right (by simp [fieldDigits] <;> omega)]
    simp only [fieldDigits,List.length_map,List.length_range]
    rw [List.getElem?_append_right (by simp <;> omega)]
    simp [show 2*D.r+i-D.r-D.r=i by omega,List.getElem?_range hi]

lemma coeffRaw_encData (D : FieldData) (k j : ℕ) (hj : j < 3) :
    coeffRaw j (D.encData++encNat k)=fieldDigits D (D.F.coeff j) := by
  unfold coeffRaw
  rw [rVec_encData,rClip_encData]
  obtain ⟨suf,hsuf⟩ := encData_prefix D
  have hstr : D.encData++encNat k=encBinList (prefixTokens D)++(suf++encNat k) := by
    rw [hsuf,List.append_assoc]
  apply List.ext_getElem
  · simp [fieldDigits]
  · intro i hi hi'
    simp only [List.length_map,List.length_range] at hi
    simp only [fieldDigits,List.getElem_map,List.getElem_range]
    have hlen : D.r+3+j*D.r+i < (prefixTokens D).length := by
      simp [prefixTokens,fieldDigits]; nlinarith
    rw [hstr,parseBinFrom_tokenStarts _ _ _ hlen]
    have he := prefix_get D j hj i hi
    simpa only [List.getElem?_eq_getElem hlen,Option.some.injEq] using he

lemma coeff_two (D : FieldData) : D.F.coeff 2=1 := by
  rw [←D.F_deg]
  exact D.F_monic.coeff_natDegree

end BranchPrinterDataRL

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open BaseFieldProgramCoreRL BranchOutputArithmeticRL BranchOutputComputeRL
open BranchPrinterCoreRL BranchPrinterDataRL
open OAI.MetricKMedian.Binary Automatic
namespace BranchPrinterFuelRL

def tensor (a b : List ℕ) := a.flatMap (fun _=>b)
def copies (c : ℕ) (a : List ℕ) := tensor (List.range c) a
def longer (a b : List ℕ) := if a.length ≤ b.length then b else a

lemma tensor_length (a b : List ℕ) : (tensor a b).length=a.length*b.length := flatMap_const_length a b
lemma copies_length (c : ℕ) (a : List ℕ) : (copies c a).length=c*a.length := by simp [copies,tensor_length]
lemma longer_length (a b : List ℕ) : (longer a b).length=max a.length b.length := by
  unfold longer
  split <;> simp_all [Nat.max_def]

lemma poly_tensor_comp {α : Type} [Automatic.Coding α] {a b : α→List ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x=>tensor (a x) (b x)) :=
  Automatic.Poly.list_flatMap (poly_comp_fst hb) ha

lemma poly_copies_comp {α : Type} [Automatic.Coding α] (c : ℕ) {a : α→List ℕ}
    (ha : Automatic.Poly a) : Automatic.Poly (fun x=>copies c (a x)) :=
  poly_tensor_comp (Automatic.Poly.const (List.range c)) ha

lemma poly_longer_comp {α : Type} [Automatic.Coding α] {a b : α→List ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x=>longer (a x) (b x)) := by
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_le_comp
    (Automatic.Poly.comp Automatic.Poly.list_length ha) (Automatic.Poly.comp Automatic.Poly.list_length hb)) hb ha

def lVec (xs : Str) := ((qRaw xs*qRaw xs-1).bits).map (fun _=>0)
def eVec (xs : Str) := (expBitsRaw xs).map (fun _=>0)
def wordVec (xs : Str) := tensor (rVec xs) (lVec xs)
def loopVec (xs : Str) := rVec xs++lVec xs++wordVec xs++eVec xs
def loopFuel (xs : Str) := List.range (loopVec xs).length

lemma poly_lVec : Automatic.Poly lVec := by
  unfold lVec
  exact Automatic.Poly.list_map (Automatic.Poly.const 0)
    (poly_natBits_comp (poly_natSub_comp (poly_natMul_comp poly_qRaw poly_qRaw) (Automatic.Poly.const 1)))
lemma poly_eVec : Automatic.Poly eVec := by
  unfold eVec
  exact Automatic.Poly.list_map (Automatic.Poly.const 0) poly_expBitsRaw
lemma poly_wordVec : Automatic.Poly wordVec := by
  unfold wordVec; exact poly_tensor_comp poly_rVec poly_lVec
lemma poly_loopVec : Automatic.Poly loopVec := by
  unfold loopVec
  exact poly_append_comp (poly_append_comp (poly_append_comp poly_rVec poly_lVec) poly_wordVec) poly_eVec
lemma poly_loopFuel : Automatic.Poly loopFuel := by
  unfold loopFuel; exact poly_list_indices_comp poly_loopVec

lemma lVec_length (xs : Str) : (lVec xs).length=labWRaw xs := by simp [lVec,labWRaw]
lemma eVec_length (xs : Str) : (eVec xs).length=(expBitsRaw xs).length := by simp [eVec]

lemma loop_ready (D : FieldData) (k : ℕ) : Ready D (loopVec (D.encData++encNat k)).length := by
  simp only [Ready,wordSize,loopVec,List.length_append,wordVec,tensor_length,rVec_encData,List.length_range,
    lVec_length,eVec_length,labWRaw_encData,expBitsRaw_encData]
  omega

-- A unary representation of the exact native workspace size.
def workspaceVec (rv lv ev : List ℕ) : List ℕ :=
  let R := tensor rv lv
  let modScr := copies 3 (tensor lv lv)++copies 8 lv++[0,0]
  let mulXScr := copies 3 R++modScr
  let mulScr := tensor (copies 3 rv++[0]) R++mulXScr
  let powScr := tensor (copies 2 (ev++[0])) R++mulScr
  let fieldScr := longer (copies 9 lv++[0,0,0]) powScr
  (lv++[0]++copies 2 R++copies 3 lv++copies 3 R++copies 21 R++[0,0,0,0,0])++fieldScr

def natWidth (r L E : ℕ) :=
  (L+1+2*(r*L)+3*L+3*(r*L)+21*(r*L)+5)+max (9*L+3) (fqPowScrW E r L)

def widthVec (xs : Str) := workspaceVec (rVec xs) (lVec xs) (eVec xs)
def widthRaw (xs : Str) := (widthVec xs).length

lemma workspace_length (rv lv ev : List ℕ) :
    (workspaceVec rv lv ev).length=natWidth rv.length lv.length ev.length := by
  simp only [workspaceVec,natWidth,tensor_length,copies_length,longer_length,List.length_append,
    List.length_cons,List.length_nil,fqPowScrW,fqMulScrW,fqMulXScrW,modMulScrW]
  congr 1 <;> congr 1 <;> ring

lemma poly_workspace_comp {α : Type} [Automatic.Coding α] {rv lv ev : α→List ℕ}
    (hr : Automatic.Poly rv) (hl : Automatic.Poly lv) (he : Automatic.Poly ev) :
    Automatic.Poly (fun x=>workspaceVec (rv x) (lv x) (ev x)) := by
  have hR := poly_tensor_comp hr hl
  have hm := poly_append_comp (poly_append_comp (poly_copies_comp 3 (poly_tensor_comp hl hl))
    (poly_copies_comp 8 hl)) (Automatic.Poly.const [0,0])
  have hmx := poly_append_comp (poly_copies_comp 3 hR) hm
  have hmul := poly_append_comp (poly_tensor_comp (poly_append_comp (poly_copies_comp 3 hr)
    (Automatic.Poly.const [0])) hR) hmx
  have hp := poly_append_comp (poly_tensor_comp (poly_copies_comp 2
    (poly_append_comp he (Automatic.Poly.const [0]))) hR) hmul
  have hfs := poly_longer_comp (poly_append_comp (poly_copies_comp 9 hl) (Automatic.Poly.const [0,0,0])) hp
  have ho := poly_append_comp (poly_append_comp (poly_append_comp (poly_append_comp
    (poly_append_comp (poly_append_comp hl (Automatic.Poly.const [0])) (poly_copies_comp 2 hR))
      (poly_copies_comp 3 hl)) (poly_copies_comp 3 hR)) (poly_copies_comp 21 hR))
      (Automatic.Poly.const [0,0,0,0,0])
  exact poly_append_comp ho hfs

lemma poly_widthVec : Automatic.Poly widthVec := by
  unfold widthVec; exact poly_workspace_comp poly_rVec poly_lVec poly_eVec
lemma poly_widthRaw : Automatic.Poly widthRaw := by
  unfold widthRaw; exact Automatic.Poly.comp Automatic.Poly.list_length poly_widthVec

lemma widthRaw_encData (D : FieldData) (k : ℕ) : widthRaw (D.encData++encNat k)=width D := by
  simp only [widthRaw,widthVec,workspace_length,rVec_encData,List.length_range,lVec_length,
    eVec_length,labWRaw_encData,expBitsRaw_encData]
  rfl

end BranchPrinterFuelRL

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open BaseFieldProgramCoreRL BranchPrinterCoreRL
open OAI.MetricKMedian.Binary Automatic
namespace BranchPrinterCompileRL

-- Match the native compiler's range and distinctness checks even on malformed data.
def rawExpand (W : ℕ) (op : Op) : List (ℕ×ℕ×ℕ) :=
  if op.1=0 then
    if op.2.1 < W then [(3,op.2.1,0)] else []
  else if op.1=1 then
    if op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.1≠op.2.2.1 then [(4,op.2.1,op.2.2.1)] else []
  else if op.1=2 then
    if op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.2.2 < W ∧ op.2.1≠op.2.2.1 ∧
      op.2.1≠op.2.2.2 ∧ op.2.2.1≠op.2.2.2 then rawCcx op.2.1 op.2.2.1 op.2.2.2 else []
  else []

def rawCompile (W : ℕ) (ops : List Op) := ops.flatMap (rawExpand W)

lemma poly_and_comp {α : Type} [Automatic.Coding α] (P Q : α→Prop)
    [DecidablePred P] [DecidablePred Q]
    (hp : Automatic.Poly (fun x=>decide (P x))) (hq : Automatic.Poly (fun x=>decide (Q x))) :
    Automatic.Poly (fun x=>decide (P x ∧ Q x)) := by
  simpa only [Bool.decide_and] using poly_boolAnd_comp hp hq

lemma poly_ne_comp {α : Type} [Automatic.Coding α] {a b : α→ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x=>decide (a x≠b x)) := by
  simpa only [decide_not] using poly_boolNot_comp (Automatic.Poly.nat_eq_comp ha hb)

lemma poly_rawExpand_comp {α : Type} [Automatic.Coding α] {W : α→ℕ} {op : α→Op}
    (hW : Automatic.Poly W) (hop : Automatic.Poly op) :
    Automatic.Poly (fun x=>rawExpand (W x) (op x)) := by
  have ht := Automatic.Poly.comp Automatic.Poly.fst hop
  have ha := Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd hop)
  have hb := Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd hop))
  have hc := Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd hop))
  have hla := Automatic.Poly.nat_lt_comp ha hW
  have hlb := Automatic.Poly.nat_lt_comp hb hW
  have hlc := Automatic.Poly.nat_lt_comp hc hW
  have hnab := poly_ne_comp ha hb
  have hnac := poly_ne_comp ha hc
  have hnbc := poly_ne_comp hb hc
  have hcn := poly_and_comp _ _ hla (poly_and_comp _ _ hlb hnab)
  have hcc := poly_and_comp _ _ hla (poly_and_comp _ _ hlb (poly_and_comp _ _ hlc
    (poly_and_comp _ _ hnab (poly_and_comp _ _ hnac hnbc))))
  have hx := poly_cons_comp (Automatic.Poly.pair (Automatic.Poly.const 3)
    (Automatic.Poly.pair ha (Automatic.Poly.const 0))) (Automatic.Poly.const [])
  have hcx := poly_cons_comp (Automatic.Poly.pair (Automatic.Poly.const 4)
    (Automatic.Poly.pair ha hb)) (Automatic.Poly.const [])
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp ht (Automatic.Poly.const 0))
    (Automatic.Poly.ite_prop hla hx (Automatic.Poly.const []))
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp ht (Automatic.Poly.const 1))
      (Automatic.Poly.ite_prop hcn hcx (Automatic.Poly.const []))
      (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp ht (Automatic.Poly.const 2))
        (Automatic.Poly.ite_prop hcc (poly_rawCcx_comp ha hb hc) (Automatic.Poly.const []))
        (Automatic.Poly.const [])))

lemma poly_rawCompile_comp {α : Type} [Automatic.Coding α] {W : α→ℕ} {ops : α→List Op}
    (hW : Automatic.Poly W) (hops : Automatic.Poly ops) :
    Automatic.Poly (fun x=>rawCompile (W x) (ops x)) :=
  Automatic.Poly.list_flatMap (poly_rawExpand_comp (poly_comp_fst hW) Automatic.Poly.snd) hops

lemma expand_eq (W : ℕ) (op : Op) : (expandOp W op).map toRawInstr=rawExpand W op := by
  unfold expandOp rawExpand
  split_ifs <;> simp [toRawInstr,mapCirc,mapInstr,rawCcx,rawCcx3,wire3,ccx3,ccx3Mid,tdg]
  repeat (first | exact rfl | constructor)

lemma compile_eq (W : ℕ) (ops : List Op) : (compileOps W ops).map toRawInstr=rawCompile W ops := by
  simp only [compileOps,rawCompile,List.map_flatMap]
  exact congrArg (List.flatMap · ops) (funext fun op=>expand_eq W op)

end BranchPrinterCompileRL

-- Generator parsing adapted from the accepted base-field power-product source,
-- Apache-2.0; the parallel contributor's source is unchanged.
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.QuadraticPowerProgram
open BaseFieldProgramCoreRL QuadraticSSADataRL QuadraticBennettRL QuadraticCircuitRL
open BranchPrinterCoreRL BranchPrinterDataRL BranchPrinterCompileRL
open BranchPrinterFuelRL (tensor tensor_length copies copies_length poly_tensor_comp poly_copies_comp lVec lVec_length poly_lVec)
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary Automatic
namespace QuadraticPrinterDataRL

/-- All numbers of the field-data code, in order. -/
def tokens (D : FieldData) : List ℕ :=
  [D.p, D.r] ++ ((List.range (D.r + 1)).map fun j => (D.f.coeff j).val) ++
    ((List.range 3).flatMap fun j => (List.range D.r).map fun l => D.digit (D.F.coeff j) l) ++
    ((List.range 2).flatMap fun j => (List.range D.r).map fun l =>
      D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff j) l)

lemma encData_eq_tokens (D : FieldData) : D.encData = encBinList (tokens D) := by
  unfold FieldData.encData encBinList tokens
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.flatMap_map, List.append_assoc, List.flatMap_assoc]

lemma rows_length (a b : ℕ) (f : ℕ → ℕ → ℕ) :
    ((List.range a).flatMap fun j => (List.range b).map (f j)).length = a * b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp; ring

lemma rows_getElem? (a b : ℕ) (f : ℕ → ℕ → ℕ) (c l : ℕ) (hc : c < a) (hl : l < b) :
    ((List.range a).flatMap fun j => (List.range b).map (f j))[c * b + l]? = some (f c l) := by
  induction a with
  | zero => omega
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hca : c < a
    · have hlt : c * b + l < a * b := by
        calc c * b + l < c * b + b := by omega
          _ = (c + 1) * b := by ring
          _ ≤ a * b := Nat.mul_le_mul_right _ hca
      rw [List.getElem?_append_left (by rw [rows_length]; exact hlt)]
      exact ih hca
    · have hca' : c = a := by omega
      subst hca'
      rw [List.getElem?_append_right (by rw [rows_length]; omega), rows_length]
      simp [hl]

lemma tokens_F (D : FieldData) (c l : ℕ) (hc : c < 3) (hl : l < D.r) :
    (tokens D)[D.r + 3 + c * D.r + l]? = some (D.digit (D.F.coeff c) l) := by
  have hlt : c * D.r + l < 3 * D.r := by
    calc c * D.r + l < c * D.r + D.r := by omega
      _ = (c + 1) * D.r := by ring
      _ ≤ 3 * D.r := Nat.mul_le_mul_right _ hc
  unfold tokens
  rw [List.getElem?_append_left (by simp [rows_length]; omega),
    List.getElem?_append_right (by simp; omega)]
  have hidx : D.r + 3 + c * D.r + l -
      ([D.p, D.r] ++ (List.range (D.r + 1)).map fun j => (D.f.coeff j).val).length = c * D.r + l := by
    simp; omega
  rw [hidx]
  exact rows_getElem? 3 D.r (fun j l => D.digit (D.F.coeff j) l) c l hc hl

lemma tokens_h (D : FieldData) (c l : ℕ) (hc : c < 2) (hl : l < D.r) :
    (tokens D)[D.r + 3 + (3 + c) * D.r + l]? =
      some (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff c) l) := by
  have hexp : (3 + c) * D.r = 3 * D.r + c * D.r := by ring
  unfold tokens
  rw [List.getElem?_append_right (by simp [rows_length]; omega)]
  have hidx : D.r + 3 + (3 + c) * D.r + l -
      ([D.p, D.r] ++ ((List.range (D.r + 1)).map fun j => (D.f.coeff j).val) ++
        (List.range 3).flatMap fun j => (List.range D.r).map fun l => D.digit (D.F.coeff j) l).length =
      c * D.r + l := by
    simp [rows_length]; omega
  rw [hidx]
  exact rows_getElem? 2 D.r
    (fun j l => D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff j) l) c l hc hl


lemma coeffRaw_eq (D : FieldData) (k c : ℕ) (x : D.Fq)
    (htok : ∀ l < D.r,(tokens D)[D.r+3+c*D.r+l]?=some (D.digit x l)) :
    coeffRaw c (D.encData++encNat k)=digL D x := by
  unfold coeffRaw digL
  rw [rVec_encData,rClip_encData]
  apply List.map_congr_left
  intro l hl
  rw [List.mem_range] at hl
  obtain ⟨hlt,heq⟩ := List.getElem?_eq_some_iff.mp (htok l hl)
  rw [encData_eq_tokens,parseBinFrom_tokenStarts (tokens D) (encNat k) _ hlt,heq]

lemma coeffRaw_h (D : FieldData) (k c : ℕ) (hc : c < 2) :
    coeffRaw (3+c) (D.encData++encNat k)=
      digL D ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff c) :=
  coeffRaw_eq D k (3+c) _ (fun l hl=>tokens_h D c l hc hl)

def rawConsts (xs : Str) : List (List ℕ) :=
  [coeffRaw 0 xs,coeffRaw 1 xs,coeffRaw 3 xs,coeffRaw 4 xs,coeffRaw 2 xs]

lemma poly_rawConsts : Automatic.Poly rawConsts :=
  poly_cons_comp (poly_coeffRaw 0) (poly_cons_comp (poly_coeffRaw 1)
    (poly_cons_comp (poly_coeffRaw 3) (poly_cons_comp (poly_coeffRaw 4)
      (poly_cons_comp (poly_coeffRaw 2) (Automatic.Poly.const [])))))

lemma rawConsts_encData (D : FieldData) (k : ℕ) : rawConsts (D.encData++encNat k)=constLists D := by
  have h3 := coeffRaw_h D k 0 (by decide)
  have h4 := coeffRaw_h D k 1 (by decide)
  have h0 := coeffRaw_eq D k 0 (D.F.coeff 0) (fun l hl=>tokens_F D 0 l (by decide) hl)
  have h1 := coeffRaw_eq D k 1 (D.F.coeff 1) (fun l hl=>tokens_F D 1 l (by decide) hl)
  have h2 := coeffRaw_eq D k 2 (D.F.coeff 2) (fun l hl=>tokens_F D 2 l (by decide) hl)
  simp only [Nat.add_zero,Nat.reduceAdd] at h3 h4
  rw [rawConsts,h0,h1,h3,h4,h2,coeff_two]
  simp [constLists,constants,coords,show List.range 5=[0,1,2,3,4] from rfl]

-- Polynomially constructed lists provide unary budgets on every input string.
def wVec (xs : Str) := lVec xs
def intVec (xs : Str) := wVec xs++[0,0]
def rWord (xs : Str) := tensor (rVec xs) (intVec xs)
def loopVec (xs : Str) := copies 2 (rWord xs)++rVec xs++intVec xs
def loopFuel (xs : Str) := List.range (loopVec xs).length
def steps (xs : Str) := List.range (wVec xs).length
def wRaw (xs : Str) := (wVec xs).length
def intRaw (xs : Str) := (intVec xs).length
def kRaw (xs : Str) := pow2Fuel (loopFuel xs) (intRaw xs)-pRaw xs

lemma poly_wVec : Automatic.Poly wVec := poly_lVec
lemma poly_intVec : Automatic.Poly intVec := poly_append_comp poly_wVec (Automatic.Poly.const [0,0])
lemma poly_rWord : Automatic.Poly rWord := poly_tensor_comp poly_rVec poly_intVec
lemma poly_loopVec : Automatic.Poly loopVec := poly_append_comp
  (poly_append_comp (poly_copies_comp 2 poly_rWord) poly_rVec) poly_intVec
lemma poly_loopFuel : Automatic.Poly loopFuel := poly_list_indices_comp poly_loopVec
lemma poly_steps : Automatic.Poly steps := poly_list_indices_comp poly_wVec
lemma poly_wRaw : Automatic.Poly wRaw := by
  unfold wRaw
  exact Automatic.Poly.comp Automatic.Poly.list_length poly_wVec
lemma poly_intRaw : Automatic.Poly intRaw := by
  unfold intRaw
  exact Automatic.Poly.comp Automatic.Poly.list_length poly_intVec
lemma poly_kRaw : Automatic.Poly kRaw :=
  poly_natSub_comp (poly_pow2Fuel_comp poly_loopFuel poly_intRaw) poly_pRaw

lemma wRaw_encData (D : FieldData) (k : ℕ) : wRaw (D.encData++encNat k)=D.labW := by
  simp [wRaw,wVec,lVec_length,labWRaw_encData]
lemma intRaw_encData (D : FieldData) (k : ℕ) : intRaw (D.encData++encNat k)=L D := by
  have hw : (wVec (D.encData++encNat k)).length=D.labW := wRaw_encData D k
  simp [intRaw,intVec,hw,L]
lemma steps_encData (D : FieldData) (k : ℕ) : steps (D.encData++encNat k)=List.range D.labW := by
  have hw : (wVec (D.encData++encNat k)).length=D.labW := wRaw_encData D k
  simp [steps,hw]
lemma loop_ready (D : FieldData) (k : ℕ) : QuadraticCircuitRL.Ready D (loopVec (D.encData++encNat k)).length := by
  have hL : (intVec (D.encData++encNat k)).length=L D := intRaw_encData D k
  simp only [QuadraticCircuitRL.Ready,R,loopVec,List.length_append,copies_length,rWord,tensor_length,
    rVec_encData,List.length_range,hL]
  omega
lemma kRaw_encData (D : FieldData) (k : ℕ) : kRaw (D.encData++encNat k)=2^(L D)-D.p := by
  have hn := loop_ready D k
  have hL : L D ≤ (loopVec (D.encData++encNat k)).length := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  simp only [kRaw,loopFuel,intRaw_encData,pRaw_encData,pow2Fuel_eq hL]

end QuadraticPrinterDataRL

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open BaseFieldProgramCoreRL QuadraticSSADataRL QuadraticBennettRL QuadraticCircuitRL
open BranchPrinterCoreRL BranchPrinterDataRL BranchPrinterCompileRL QuadraticPrinterDataRL
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary Automatic
namespace QuadraticPrinterCommandsRL

lemma poly_cmd4_comp {α : Type} [Automatic.Coding α] {t a b c : α→ℕ}
    (ht : Automatic.Poly t) (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x=>(t x,a x,b x,c x)) :=
  Automatic.Poly.pair ht (Automatic.Poly.pair ha (Automatic.Poly.pair hb hc))

lemma poly_binary_comp {α : Type} [Automatic.Coding α] (t : ℕ) {a b : α→ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x=>(t,a x,b x,0)) :=
  poly_cmd4_comp (Automatic.Poly.const t) ha hb (Automatic.Poly.const 0)

lemma poly_sqRef_comp {α : Type} [Automatic.Coding α] {s a m : α→ℕ}
    (hs : Automatic.Poly s) (ha : Automatic.Poly a) (hm : Automatic.Poly m) :
    Automatic.Poly (fun x=>sqRef (s x) (a x) (m x)) :=
  Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hm (Automatic.Poly.const 0)) ha
    (poly_natAdd_comp (poly_natAdd_comp hs (poly_natMul_comp (Automatic.Poly.const 20)
      (poly_natSub_comp hm (Automatic.Poly.const 1)))) (Automatic.Poly.const 7))

lemma poly_accRef_comp {α : Type} [Automatic.Coding α] {s m : α→ℕ}
    (hs : Automatic.Poly s) (hm : Automatic.Poly m) : Automatic.Poly (fun x=>accRef (s x) (m x)) :=
  Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hm (Automatic.Poly.const 0)) (Automatic.Poly.const 6)
    (poly_natAdd_comp (poly_natAdd_comp hs (poly_natMul_comp (Automatic.Poly.const 20)
      (poly_natSub_comp hm (Automatic.Poly.const 1)))) (Automatic.Poly.const 18))

lemma poly_mulCmds_comp {α : Type} [Automatic.Coding α] {n a b : α→ℕ}
    (hn : Automatic.Poly n) (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x=>mulCmds (n x) (a x) (b x)) := by
  have ha1 := poly_natAdd_comp ha (Automatic.Poly.const 1)
  have hb1 := poly_natAdd_comp hb (Automatic.Poly.const 1)
  have hnC : ∀ c : ℕ,Automatic.Poly (fun x=>n x+c) := fun c=>poly_natAdd_comp hn (Automatic.Poly.const c)
  exact poly_cons_comp (poly_binary_comp 4 ha hb)
    (poly_cons_comp (poly_binary_comp 4 ha1 hb1)
    (poly_cons_comp (poly_binary_comp 4 ha hb1)
    (poly_cons_comp (poly_binary_comp 4 ha1 hb)
    (poly_cons_comp (poly_binary_comp 4 (Automatic.Poly.const 2) (hnC 1))
    (poly_cons_comp (poly_binary_comp 4 (Automatic.Poly.const 3) (hnC 1))
    (poly_cons_comp (poly_binary_comp 2 (hnC 2) (hnC 3))
    (poly_cons_comp (poly_binary_comp 3 hn (hnC 4))
    (poly_cons_comp (poly_binary_comp 3 (hnC 6) (hnC 5)) (Automatic.Poly.const [])))))))))

lemma poly_stepCmds_comp {α : Type} [Automatic.Coding α] {n a b c : α→ℕ}
    (hn : Automatic.Poly n) (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x=>stepCmds (n x) (a x) (b x) (c x)) := by
  have hnC : ∀ i : ℕ,Automatic.Poly (fun x=>n x+i) := fun i=>poly_natAdd_comp hn (Automatic.Poly.const i)
  exact poly_append_comp (poly_append_comp (poly_mulCmds_comp hn ha ha) (poly_mulCmds_comp (hnC 9) hb ha))
    (poly_cons_comp (poly_cmd4_comp (Automatic.Poly.const 5) hc (hnC 16) hb)
    (poly_cons_comp (poly_cmd4_comp (Automatic.Poly.const 5) hc (hnC 17) (poly_natAdd_comp hb (Automatic.Poly.const 1)))
      (Automatic.Poly.const [])))

def powerCmdsRaw (steps : List ℕ) (start x eoff : ℕ) :=
  steps.flatMap (fun j=>stepCmds (start+20*j) (sqRef start x j) (accRef start j) (eoff+j))

lemma poly_powerCmdsRaw_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {steps : α→List ℕ} {start x eoff : α→ℕ} (ht : Automatic.Poly steps)
    (hs : Automatic.Poly start) (hx : Automatic.Poly x) (he : Automatic.Poly eoff) :
    Automatic.Poly (fun a=>powerCmdsRaw (steps a) (start a) (x a) (eoff a)) := by
  have hs' := poly_comp_fst (β:=ℕ) hs
  have hx' := poly_comp_fst (β:=ℕ) hx
  have he' := poly_comp_fst (β:=ℕ) he
  have hj : Automatic.Poly (fun a : α×ℕ=>a.2) := Automatic.Poly.snd
  exact Automatic.Poly.list_flatMap
    (poly_stepCmds_comp (poly_natAdd_comp hs' (poly_natMul_comp (Automatic.Poly.const 20) hj))
      (poly_sqRef_comp hs' hx' hj) (poly_accRef_comp hs' hj) (poly_natAdd_comp he' hj)) ht

def pmCmdsRaw (ss : List ℕ) (eoff : ℕ) : List Cmd := initCmds++powerCmdsRaw ss 8 4 eoff++
  powerCmdsRaw ss (8+20*ss.length) 0 (eoff+ss.length)++
  mulCmds (8+40*ss.length) (accRef 8 ss.length) (accRef (8+20*ss.length) ss.length)

def esCmdsRaw (add : Bool) (ss : List ℕ) (eoff : ℕ) : List Cmd := initCmds++powerCmdsRaw ss 8 4 eoff++
  [if add then cmdAdd 0 (accRef 8 ss.length) else cmdSub 0 (accRef 8 ss.length),
   if add then cmdAdd 1 (accRef 8 ss.length+1) else cmdSub 1 (accRef 8 ss.length+1)]

lemma pmCmdsRaw_eq (E eoff : ℕ) : pmCmdsRaw (List.range E) eoff=pmCmds E eoff := by
  simp only [pmCmdsRaw,List.length_range,powerCmdsRaw,pmCmds,powerCmds]
lemma esCmdsRaw_eq (add : Bool) (E eoff : ℕ) : esCmdsRaw add (List.range E) eoff=esCmds add E eoff := by
  simp only [esCmdsRaw,List.length_range,powerCmdsRaw,esCmds,powerCmds]

lemma poly_pmCmdsRaw_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {ss : α→List ℕ} {eoff : α→ℕ} (ht : Automatic.Poly ss) (he : Automatic.Poly eoff) :
    Automatic.Poly (fun x=>pmCmdsRaw (ss x) (eoff x)) := by
  have hlen := Automatic.Poly.comp Automatic.Poly.list_length ht
  have hstart := poly_natAdd_comp (Automatic.Poly.const 8) (poly_natMul_comp (Automatic.Poly.const 20) hlen)
  exact poly_append_comp (poly_append_comp (poly_append_comp (Automatic.Poly.const initCmds)
    (poly_powerCmdsRaw_comp ht (Automatic.Poly.const 8) (Automatic.Poly.const 4) he))
    (poly_powerCmdsRaw_comp ht hstart (Automatic.Poly.const 0) (poly_natAdd_comp he hlen)))
    (poly_mulCmds_comp (poly_natAdd_comp (Automatic.Poly.const 8) (poly_natMul_comp (Automatic.Poly.const 40) hlen))
      (poly_accRef_comp (Automatic.Poly.const 8) hlen) (poly_accRef_comp hstart hlen))

lemma poly_esCmdsRaw_comp {α : Type} [Automatic.Coding α] [Inhabited α] (add : Bool)
    {ss : α→List ℕ} {eoff : α→ℕ} (ht : Automatic.Poly ss) (he : Automatic.Poly eoff) :
    Automatic.Poly (fun x=>esCmdsRaw add (ss x) (eoff x)) := by
  have hlen := Automatic.Poly.comp Automatic.Poly.list_length ht
  have hacc := poly_accRef_comp (Automatic.Poly.const 8) hlen
  have hprefix := poly_append_comp (Automatic.Poly.const initCmds)
    (poly_powerCmdsRaw_comp ht (Automatic.Poly.const 8) (Automatic.Poly.const 4) he)
  cases add
  · exact poly_append_comp hprefix (poly_cons_comp (poly_binary_comp 3 (Automatic.Poly.const 0) hacc)
      (poly_cons_comp (poly_binary_comp 3 (Automatic.Poly.const 1) (poly_natAdd_comp hacc (Automatic.Poly.const 1)))
        (Automatic.Poly.const [])))
  · exact poly_append_comp hprefix (poly_cons_comp (poly_binary_comp 2 (Automatic.Poly.const 0) hacc)
      (poly_cons_comp (poly_binary_comp 2 (Automatic.Poly.const 1) (poly_natAdd_comp hacc (Automatic.Poly.const 1)))
        (Automatic.Poly.const [])))

end QuadraticPrinterCommandsRL

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open BaseFieldProgramCoreRL QuadraticSSADataRL QuadraticBennettRL QuadraticCircuitRL
open QuadraticFieldCellsRL QuadraticCopyWordsRL QuadraticSSACompilerRL
open BranchPrinterCoreRL BranchPrinterDataRL BranchPrinterCompileRL
open QuadraticPrinterDataRL QuadraticPrinterCommandsRL
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary Automatic
namespace QuadraticPrinterOpsRL

lemma poly_loadOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel digs : α→List ℕ}
    {r dst L : α→ℕ} (hf : Automatic.Poly fuel) (hg : Automatic.Poly digs)
    (hr : Automatic.Poly r) (hd : Automatic.Poly dst) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x=>loadOps (fuel x) (digs x) (r x) (dst x) (L x)) :=
  Automatic.Poly.list_flatMap
    (poly_initConstOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst hd) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (Automatic.Poly.list_getD_comp 0 (poly_comp_fst hg) Automatic.Poly.snd) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)

lemma poly_copyWordsOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α→List ℕ}
    {r src dst aL bL len : α→ℕ} (hf : Automatic.Poly fuel) (hr : Automatic.Poly r)
    (hs : Automatic.Poly src) (hd : Automatic.Poly dst) (ha : Automatic.Poly aL)
    (hb : Automatic.Poly bL) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x=>copyWordsOps (fuel x) (r x) (src x) (dst x) (aL x) (bL x) (len x)) :=
  Automatic.Poly.list_flatMap
    (poly_cnotCopyOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst hs) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst ha)))
      (poly_natAdd_comp (poly_comp_fst hd) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hb)))
      (poly_comp_fst hl)) (poly_rangeFuel_comp hf hr)

lemma poly_compileCmd_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {fuel negF : α→List ℕ} {cs : α→List (List ℕ)} {r w L source B nreg M K n : α→ℕ} {c : α→Cmd}
    (hf : Automatic.Poly fuel) (hneg : Automatic.Poly negF) (hcs : Automatic.Poly cs)
    (hr : Automatic.Poly r) (hw : Automatic.Poly w) (hL : Automatic.Poly L)
    (hs : Automatic.Poly source) (hB : Automatic.Poly B) (hreg : Automatic.Poly nreg)
    (hM : Automatic.Poly M) (hK : Automatic.Poly K) (hn : Automatic.Poly n) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x=>compileCmd (fuel x) (negF x) (cs x) (r x) (w x) (L x)
      (source x) (B x) (nreg x) (M x) (K x) (n x) (c x)) := by
  have ht := Automatic.Poly.comp Automatic.Poly.fst hc
  have ha := Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd hc)
  have hb := Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd hc))
  have hcc := Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd hc))
  have hR := poly_natMul_comp hr hL
  have hd := poly_natAdd_comp hB (poly_natMul_comp hn hR)
  have hscr := poly_natAdd_comp hB (poly_natMul_comp hreg hR)
  have hra := poly_natAdd_comp hB (poly_natMul_comp ha hR)
  have hrb := poly_natAdd_comp hB (poly_natMul_comp hb hR)
  have hrc := poly_natAdd_comp hB (poly_natMul_comp hcc hR)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp ht (Automatic.Poly.const 0))
    (poly_loadOps_comp hf (Automatic.Poly.list_getD_comp [] hcs ha) hr hd hL)
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp ht (Automatic.Poly.const 1))
      (poly_copyWordsOps_comp hf hr (poly_natAdd_comp hs (poly_natMul_comp ha (poly_natMul_comp hr hw))) hd hw hL hw)
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp ht (Automatic.Poly.const 2))
      (poly_fqAddOps_comp hf hr hra hrb hd hscr hK hL)
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp ht (Automatic.Poly.const 3))
      (poly_fqSubOps_comp hf hr hra hrb hd hscr hM hK hL)
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp ht (Automatic.Poly.const 4))
      (poly_fqMulOps_comp hf hneg hr hra hrb hd hscr hK hL)
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp ht (Automatic.Poly.const 5))
      (poly_muxCopyOps_comp hf ha hrb hrc hd hR) (Automatic.Poly.const []))))))

def seqRaw (fuel negF : List ℕ) (cs : List (List ℕ)) (r w L source B nreg M K n : ℕ) (prog : List Cmd) :=
  (List.range prog.length).flatMap (fun j=>compileCmd fuel negF cs r w L source B nreg M K (n+j) (prog[j]?.getD cmdZero))

lemma seqRaw_eq (fuel negF : List ℕ) (cs : List (List ℕ)) (r w L source B nreg M K n : ℕ) (prog : List Cmd) :
    seqRaw fuel negF cs r w L source B nreg M K n prog=
      compileSeq fuel negF cs r w L source B nreg M K n prog := by
  induction prog generalizing n with
  | nil=>rfl
  | cons c rest ih=>
    simp only [seqRaw,List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,
      List.getElem?_cons_zero,Option.getD_some,Nat.add_zero,compileSeq]
    congr 1
    rw [←ih]
    unfold seqRaw
    apply List.flatMap_congr
    intro j hj
    simp only [Function.comp_apply,List.getElem?_cons_succ]
    congr 1 <;> omega

lemma poly_seqRaw_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {fuel negF : α→List ℕ} {cs : α→List (List ℕ)} {r w L source B nreg M K n : α→ℕ} {prog : α→List Cmd}
    (hf : Automatic.Poly fuel) (hneg : Automatic.Poly negF) (hcs : Automatic.Poly cs)
    (hr : Automatic.Poly r) (hw : Automatic.Poly w) (hL : Automatic.Poly L)
    (hs : Automatic.Poly source) (hB : Automatic.Poly B) (hreg : Automatic.Poly nreg)
    (hM : Automatic.Poly M) (hK : Automatic.Poly K) (hn : Automatic.Poly n) (hp : Automatic.Poly prog) :
    Automatic.Poly (fun x=>seqRaw (fuel x) (negF x) (cs x) (r x) (w x) (L x)
      (source x) (B x) (nreg x) (M x) (K x) (n x) (prog x)) :=
  Automatic.Poly.list_flatMap
    (poly_compileCmd_comp (poly_comp_fst hf) (poly_comp_fst hneg) (poly_comp_fst hcs)
      (poly_comp_fst hr) (poly_comp_fst hw) (poly_comp_fst hL) (poly_comp_fst hs) (poly_comp_fst hB)
      (poly_comp_fst hreg) (poly_comp_fst hM) (poly_comp_fst hK)
      (poly_natAdd_comp (poly_comp_fst hn) Automatic.Poly.snd)
      (Automatic.Poly.list_getD_comp cmdZero (poly_comp_fst hp) Automatic.Poly.snd))
    (poly_list_indices_comp hp)

def programRaw (fuel negF : List ℕ) (cs : List (List ℕ)) (r w L source B dst outRef M K : ℕ) (prog : List Cmd) :=
  let comp := seqRaw fuel negF cs r w L source B prog.length M K 0 prog
  comp++copyWordsOps fuel (2*r) (B+outRef*(r*L)) dst L w w++comp.reverse

lemma programRaw_native (D : FieldData) (fuel : List ℕ) (B LL source dst outRef : ℕ) (prog : List Cmd) :
    programRaw fuel (negFList D) (constLists D) D.r D.labW LL source B dst outRef D.p (2^LL-D.p) prog=
      programOps D fuel B LL source dst outRef prog := by
  simp only [programRaw,seqRaw_eq,programOps,computation]

lemma poly_programRaw_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {fuel negF : α→List ℕ} {cs : α→List (List ℕ)} {r w L source B dst outRef M K : α→ℕ} {prog : α→List Cmd}
    (hf : Automatic.Poly fuel) (hneg : Automatic.Poly negF) (hcs : Automatic.Poly cs)
    (hr : Automatic.Poly r) (hw : Automatic.Poly w) (hL : Automatic.Poly L)
    (hs : Automatic.Poly source) (hB : Automatic.Poly B) (hd : Automatic.Poly dst) (ho : Automatic.Poly outRef)
    (hM : Automatic.Poly M) (hK : Automatic.Poly K) (hp : Automatic.Poly prog) :
    Automatic.Poly (fun x=>programRaw (fuel x) (negF x) (cs x) (r x) (w x) (L x)
      (source x) (B x) (dst x) (outRef x) (M x) (K x) (prog x)) := by
  have hcomp := poly_seqRaw_comp hf hneg hcs hr hw hL hs hB
    (Automatic.Poly.comp Automatic.Poly.list_length hp) hM hK (Automatic.Poly.const 0) hp
  exact poly_append_comp (poly_append_comp hcomp
    (poly_copyWordsOps_comp hf (poly_natMul_comp (Automatic.Poly.const 2) hr)
      (poly_natAdd_comp hB (poly_natMul_comp ho (poly_natMul_comp hr hL))) hd hL hw hw))
    (poly_listReverse_comp hcomp)

end QuadraticPrinterOpsRL

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open BaseFieldProgramCoreRL QuadraticSSADataRL QuadraticBennettRL QuadraticCircuitRL
open BranchPrinterCoreRL BranchPrinterDataRL BranchPrinterCompileRL
open BranchPrinterFuelRL (tensor tensor_length copies copies_length poly_tensor_comp poly_copies_comp)
open QuadraticPrinterDataRL QuadraticPrinterCommandsRL QuadraticPrinterOpsRL
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary Automatic
namespace QuadraticPrinterLayoutRL

def eoffRaw (xs : Str) := 2*(rClip xs*wRaw xs)
def pmIRaw (xs : Str) := eoffRaw xs+(wRaw xs+wRaw xs)
def esIRaw (xs : Str) := eoffRaw xs+wRaw xs
def pmBRaw (xs : Str) := pmIRaw xs+eoffRaw xs
def esBRaw (xs : Str) := esIRaw xs+eoffRaw xs
def pmRefRaw (xs : Str) := 15+40*wRaw xs
def esRefRaw (xs : Str) := 8+20*wRaw xs

def pmProgRaw (xs : Str) := pmCmdsRaw (steps xs) (eoffRaw xs)
def esProgRaw (add : Bool) (xs : Str) := esCmdsRaw add (steps xs) (eoffRaw xs)

lemma poly_eoffRaw : Automatic.Poly eoffRaw := by
  unfold eoffRaw
  exact poly_natMul_comp (Automatic.Poly.const 2) (poly_natMul_comp poly_rClip poly_wRaw)
lemma poly_pmIRaw : Automatic.Poly pmIRaw := by
  unfold pmIRaw
  exact poly_natAdd_comp poly_eoffRaw (poly_natAdd_comp poly_wRaw poly_wRaw)
lemma poly_esIRaw : Automatic.Poly esIRaw := by
  unfold esIRaw
  exact poly_natAdd_comp poly_eoffRaw poly_wRaw
lemma poly_pmBRaw : Automatic.Poly pmBRaw := by
  unfold pmBRaw
  exact poly_natAdd_comp poly_pmIRaw poly_eoffRaw
lemma poly_esBRaw : Automatic.Poly esBRaw := by
  unfold esBRaw
  exact poly_natAdd_comp poly_esIRaw poly_eoffRaw
lemma poly_pmRefRaw : Automatic.Poly pmRefRaw := by
  unfold pmRefRaw
  exact poly_natAdd_comp (Automatic.Poly.const 15) (poly_natMul_comp (Automatic.Poly.const 40) poly_wRaw)
lemma poly_esRefRaw : Automatic.Poly esRefRaw := by
  unfold esRefRaw
  exact poly_natAdd_comp (Automatic.Poly.const 8) (poly_natMul_comp (Automatic.Poly.const 20) poly_wRaw)
lemma poly_pmProgRaw : Automatic.Poly pmProgRaw := poly_pmCmdsRaw_comp poly_steps poly_eoffRaw
lemma poly_esProgRaw (add : Bool) : Automatic.Poly (esProgRaw add) := poly_esCmdsRaw_comp add poly_steps poly_eoffRaw

lemma eoffRaw_encData (D : FieldData) (k : ℕ) : eoffRaw (D.encData++encNat k)=2*rw D := by
  simp [eoffRaw,rClip_encData,wRaw_encData,rw]
lemma pmIRaw_encData (D : FieldData) (k : ℕ) : pmIRaw (D.encData++encNat k)=pmI D := by
  simp only [pmIRaw,eoffRaw_encData,wRaw_encData,pmI,rw,Nat.mul_assoc]
lemma esIRaw_encData (D : FieldData) (k : ℕ) : esIRaw (D.encData++encNat k)=esI D := by
  simp only [esIRaw,eoffRaw_encData,wRaw_encData,esI,rw,Nat.mul_assoc]
lemma pmBRaw_encData (D : FieldData) (k : ℕ) : pmBRaw (D.encData++encNat k)=pmB D := by
  simp only [pmBRaw,pmIRaw_encData,eoffRaw_encData,pmB,rw,Nat.mul_assoc]
lemma esBRaw_encData (D : FieldData) (k : ℕ) : esBRaw (D.encData++encNat k)=esB D := by
  simp only [esBRaw,esIRaw_encData,eoffRaw_encData,esB,rw,Nat.mul_assoc]
lemma pmRefRaw_encData (D : FieldData) (k : ℕ) : pmRefRaw (D.encData++encNat k)=pmRef D := by
  simp [pmRefRaw,wRaw_encData,pmRef]
lemma esRefRaw_encData (D : FieldData) (k : ℕ) : esRefRaw (D.encData++encNat k)=esRef D := by
  simp [esRefRaw,wRaw_encData,esRef]
lemma pmProgRaw_encData (D : FieldData) (k : ℕ) : pmProgRaw (D.encData++encNat k)=pmProg D := by
  simp only [pmProgRaw,steps_encData,eoffRaw_encData,pmCmdsRaw_eq,pmProg]
lemma esProgRaw_encData (D : FieldData) (k : ℕ) (add : Bool) : esProgRaw add (D.encData++encNat k)=esProg D add := by
  simp only [esProgRaw,steps_encData,eoffRaw_encData,esCmdsRaw_eq,esProg]

-- Lists with exactly the native workspace widths; their construction is polynomial.
def workspaceVec (pm : Bool) (rv wv lv : List ℕ) (prog : List Cmd) :=
  let nr := tensor rv wv
  let R := tensor rv lv
  let modScr := copies 3 (tensor lv lv)++copies 8 lv++[0,0]
  let mulScr := tensor (copies 3 rv++[0]) R++copies 3 R++modScr
  let base := copies 4 nr++(if pm then copies 2 wv else wv)
  base++tensor (prog.map (fun _=>0)) R++mulScr

def natWidth (pm : Bool) (r w LL m : ℕ) :=
  (4*(r*w)+(if pm then 2*w else w))+m*(r*LL)+fqMulScrW r LL

lemma workspace_length (pm : Bool) (rv wv lv : List ℕ) (prog : List Cmd) :
    (workspaceVec pm rv wv lv prog).length=natWidth pm rv.length wv.length lv.length prog.length := by
  cases pm <;> simp only [workspaceVec,natWidth,tensor_length,copies_length,List.length_append,
    List.length_map,List.length_cons,List.length_nil,Bool.false_eq_true,ite_true,ite_false,
    fqMulScrW,fqMulXScrW,modMulScrW] <;> ring

lemma poly_workspace_comp {α : Type} [Automatic.Coding α] [Inhabited α] (pm : Bool)
    {rv wv lv : α→List ℕ} {prog : α→List Cmd}
    (hr : Automatic.Poly rv) (hw : Automatic.Poly wv) (hl : Automatic.Poly lv) (hp : Automatic.Poly prog) :
    Automatic.Poly (fun x=>workspaceVec pm (rv x) (wv x) (lv x) (prog x)) := by
  have hnr := poly_tensor_comp hr hw
  have hR := poly_tensor_comp hr hl
  have hmod := poly_append_comp (poly_append_comp (poly_copies_comp 3 (poly_tensor_comp hl hl))
    (poly_copies_comp 8 hl)) (Automatic.Poly.const [0,0])
  have hmul := poly_append_comp (poly_append_comp (poly_tensor_comp
    (poly_append_comp (poly_copies_comp 3 hr) (Automatic.Poly.const [0])) hR) (poly_copies_comp 3 hR)) hmod
  have htemp := poly_tensor_comp (Automatic.Poly.list_map (f:=fun (_ : α) (_ : Cmd)=>(0 : ℕ)) (Automatic.Poly.const 0) hp) hR
  cases pm
  · exact poly_append_comp (poly_append_comp (poly_append_comp (poly_copies_comp 4 hnr) hw) htemp) hmul
  · exact poly_append_comp (poly_append_comp (poly_append_comp (poly_copies_comp 4 hnr) (poly_copies_comp 2 hw)) htemp) hmul

def pmWidthVec (xs : Str) := workspaceVec true (rVec xs) (wVec xs) (intVec xs) (pmProgRaw xs)
def esWidthVec (xs : Str) := workspaceVec false (rVec xs) (wVec xs) (intVec xs) (esProgRaw false xs)
def pmWidthRaw (xs : Str) := (pmWidthVec xs).length
def esWidthRaw (xs : Str) := (esWidthVec xs).length

lemma poly_pmWidthVec : Automatic.Poly pmWidthVec :=
  poly_workspace_comp true poly_rVec poly_wVec poly_intVec poly_pmProgRaw
lemma poly_esWidthVec : Automatic.Poly esWidthVec :=
  poly_workspace_comp false poly_rVec poly_wVec poly_intVec (poly_esProgRaw false)
lemma poly_pmWidthRaw : Automatic.Poly pmWidthRaw := by
  unfold pmWidthRaw
  exact Automatic.Poly.comp Automatic.Poly.list_length poly_pmWidthVec
lemma poly_esWidthRaw : Automatic.Poly esWidthRaw := by
  unfold esWidthRaw
  exact Automatic.Poly.comp Automatic.Poly.list_length poly_esWidthVec

lemma pmWidthRaw_encData (D : FieldData) (k : ℕ) : pmWidthRaw (D.encData++encNat k)=pmW D := by
  have hw : (wVec (D.encData++encNat k)).length=D.labW := wRaw_encData D k
  have hL : (intVec (D.encData++encNat k)).length=L D := intRaw_encData D k
  simp only [pmWidthRaw,pmWidthVec,workspace_length,rVec_encData,List.length_range,hw,hL,pmProgRaw_encData,
    natWidth,ite_true,pmW,pmB,pmI,R]
  ring
lemma esWidthRaw_encData (D : FieldData) (k : ℕ) : esWidthRaw (D.encData++encNat k)=esW D := by
  have hw : (wVec (D.encData++encNat k)).length=D.labW := wRaw_encData D k
  have hL : (intVec (D.encData++encNat k)).length=L D := intRaw_encData D k
  simp only [esWidthRaw,esWidthVec,workspace_length,rVec_encData,List.length_range,hw,hL,esProgRaw_encData,
    natWidth,Bool.false_eq_true,ite_false,esW,esB,esI,R]
  ring

end QuadraticPrinterLayoutRL

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open BaseFieldProgramCoreRL QuadraticSSADataRL QuadraticBennettRL QuadraticCircuitRL
open BranchPrinterCoreRL BranchPrinterDataRL BranchPrinterCompileRL
open QuadraticPrinterDataRL QuadraticPrinterCommandsRL QuadraticPrinterOpsRL QuadraticPrinterLayoutRL
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary Automatic
namespace QuadraticPrinterFinalRL

def pmOpsRaw (xs : Str) := programRaw (loopFuel xs) (negFRaw xs) (rawConsts xs)
  (rClip xs) (wRaw xs) (intRaw xs) 0 (pmBRaw xs) (pmIRaw xs) (pmRefRaw xs) (pRaw xs) (kRaw xs) (pmProgRaw xs)

def esStageRaw (add : Bool) (xs : Str) := programRaw (loopFuel xs) (negFRaw xs) (rawConsts xs)
  (rClip xs) (wRaw xs) (intRaw xs) (if add then esIRaw xs else 0) (esBRaw xs)
  (if add then 0 else esIRaw xs) (esRefRaw xs) (pRaw xs) (kRaw xs) (esProgRaw add xs)

def esOpsRaw (xs : Str) := esStageRaw false xs++esStageRaw true xs++
  swapRangeOps (loopFuel xs) 0 (esIRaw xs) (eoffRaw xs)

def gatesPM (xs : Str) := rawCompile (pmWidthRaw xs) (pmOpsRaw xs)
def gatesES (xs : Str) := rawCompile (esWidthRaw xs) (esOpsRaw xs)

lemma poly_pmOpsRaw : Automatic.Poly pmOpsRaw :=
  poly_programRaw_comp poly_loopFuel poly_negFRaw poly_rawConsts poly_rClip poly_wRaw poly_intRaw
    (Automatic.Poly.const 0) poly_pmBRaw poly_pmIRaw poly_pmRefRaw poly_pRaw poly_kRaw poly_pmProgRaw

lemma poly_esStageRaw (add : Bool) : Automatic.Poly (esStageRaw add) := by
  cases add
  · exact poly_programRaw_comp poly_loopFuel poly_negFRaw poly_rawConsts poly_rClip poly_wRaw poly_intRaw
      (Automatic.Poly.const 0) poly_esBRaw poly_esIRaw poly_esRefRaw poly_pRaw poly_kRaw (poly_esProgRaw false)
  · exact poly_programRaw_comp poly_loopFuel poly_negFRaw poly_rawConsts poly_rClip poly_wRaw poly_intRaw
      poly_esIRaw poly_esBRaw (Automatic.Poly.const 0) poly_esRefRaw poly_pRaw poly_kRaw (poly_esProgRaw true)

lemma poly_esOpsRaw : Automatic.Poly esOpsRaw :=
  poly_append_comp (poly_append_comp (poly_esStageRaw false) (poly_esStageRaw true))
    (poly_swapRangeOps_comp poly_loopFuel (Automatic.Poly.const 0) poly_esIRaw poly_eoffRaw)

lemma poly_gatesPM : Automatic.Poly gatesPM := poly_rawCompile_comp poly_pmWidthRaw poly_pmOpsRaw
lemma poly_gatesES : Automatic.Poly gatesES := poly_rawCompile_comp poly_esWidthRaw poly_esOpsRaw

lemma pmOpsRaw_encData (D : FieldData) (k : ℕ) :
    pmOpsRaw (D.encData++encNat k)=pmOps D (loopFuel (D.encData++encNat k)) := by
  unfold pmOpsRaw
  rw [negFRaw_encData,rawConsts_encData,rClip_encData,wRaw_encData,intRaw_encData,pmBRaw_encData,
    pmIRaw_encData,pmRefRaw_encData,pRaw_encData,kRaw_encData,pmProgRaw_encData,programRaw_native]
  rfl

lemma esStageRaw_encData (D : FieldData) (k : ℕ) (add : Bool) :
    esStageRaw add (D.encData++encNat k)=esStage D (loopFuel (D.encData++encNat k)) add := by
  unfold esStageRaw
  rw [negFRaw_encData,rawConsts_encData,rClip_encData,wRaw_encData,intRaw_encData,esBRaw_encData,
    esIRaw_encData,esRefRaw_encData,pRaw_encData,kRaw_encData,esProgRaw_encData,programRaw_native]
  rfl

lemma esOpsRaw_encData (D : FieldData) (k : ℕ) :
    esOpsRaw (D.encData++encNat k)=esOps D (loopFuel (D.encData++encNat k)) := by
  unfold esOpsRaw
  rw [esStageRaw_encData,esStageRaw_encData,esIRaw_encData,eoffRaw_encData]
  rfl

lemma gatesPM_encData (D : FieldData) (k : ℕ) :
    gatesPM (D.encData++encNat k)=
      (pmCircuit D (loopVec (D.encData++encNat k)).length).map toRawInstr := by
  rw [gatesPM,pmWidthRaw_encData,pmOpsRaw_encData]
  exact (compile_eq _ _).symm
lemma gatesES_encData (D : FieldData) (k : ℕ) :
    gatesES (D.encData++encNat k)=
      (esCircuit D (loopVec (D.encData++encNat k)).length).map toRawInstr := by
  rw [gatesES,esWidthRaw_encData,esOpsRaw_encData]
  exact (compile_eq _ _).symm

-- The encoding budget is 4 plus the actual width plus the actual raw gate count.
def serVec (wv : List ℕ) (gs : List (ℕ×ℕ×ℕ)) := [0,0,0,0]++wv++gs.map (fun _=>0)
def serFuel (wv : List ℕ) (gs : List (ℕ×ℕ×ℕ)) := List.range (serVec wv gs).length

def serialize (wv : List ℕ) (gs : List (ℕ×ℕ×ℕ)) :=
  encNatFuel (serFuel wv gs) wv.length++encRawLayerFuel (serFuel wv gs) gs

lemma poly_serVec_comp {α : Type} [Automatic.Coding α]
    {wv : α→List ℕ} {gs : α→List (ℕ×ℕ×ℕ)} (hw : Automatic.Poly wv) (hg : Automatic.Poly gs) :
    Automatic.Poly (fun x=>serVec (wv x) (gs x)) :=
  poly_append_comp (poly_append_comp (Automatic.Poly.const [0,0,0,0]) hw)
    (Automatic.Poly.list_map (Automatic.Poly.const 0) hg)
lemma poly_serFuel_comp {α : Type} [Automatic.Coding α]
    {wv : α→List ℕ} {gs : α→List (ℕ×ℕ×ℕ)} (hw : Automatic.Poly wv) (hg : Automatic.Poly gs) :
    Automatic.Poly (fun x=>serFuel (wv x) (gs x)) :=
  poly_list_indices_comp (poly_serVec_comp hw hg)
lemma poly_serialize_comp {α : Type} [Automatic.Coding α]
    {wv : α→List ℕ} {gs : α→List (ℕ×ℕ×ℕ)} (hw : Automatic.Poly wv) (hg : Automatic.Poly gs) :
    Automatic.Poly (fun x=>serialize (wv x) (gs x)) :=
  poly_append_comp (poly_encNatFuel_comp (poly_serFuel_comp hw hg) (Automatic.Poly.comp Automatic.Poly.list_length hw))
    (poly_encRawLayerFuel_comp (poly_serFuel_comp hw hg) hg)

lemma serialize_eq {W : ℕ} (wv : List ℕ) (C : List (Instr W)) (hw : wv.length=W) :
    serialize wv (C.map toRawInstr)=encNat W++encLayer C := by
  have hlen : (serVec wv (C.map toRawInstr)).length=4+W+C.length := by
    simp [serVec,hw] <;> omega
  have h4 : 4 ≤ (serVec wv (C.map toRawInstr)).length := by omega
  have hW : W ≤ (serVec wv (C.map toRawInstr)).length := by omega
  have hC : C.length ≤ (serVec wv (C.map toRawInstr)).length := by omega
  simp only [serialize,serFuel,hw,encNatFuel_eq hW,encRawLayerFuel_eq h4 hW C hC]

def buildPM (xs : Str) := serialize (pmWidthVec xs) (gatesPM xs)
def buildES (xs : Str) := serialize (esWidthVec xs) (gatesES xs)
lemma poly_buildPM : Automatic.Poly buildPM := poly_serialize_comp poly_pmWidthVec poly_gatesPM
lemma poly_buildES : Automatic.Poly buildES := poly_serialize_comp poly_esWidthVec poly_gatesES

lemma buildPM_encData (D : FieldData) (k : ℕ) :
    buildPM (D.encData++encNat k)=encNat (pmW D)++
      encLayer (pmCircuit D (loopVec (D.encData++encNat k)).length) := by
  rw [buildPM,gatesPM_encData]
  exact serialize_eq _ _ (pmWidthRaw_encData D k)
lemma buildES_encData (D : FieldData) (k : ℕ) :
    buildES (D.encData++encNat k)=encNat (esW D)++
      encLayer (esCircuit D (loopVec (D.encData++encNat k)).length) := by
  rw [buildES,gatesES_encData]
  exact serialize_eq _ _ (esWidthRaw_encData D k)

end QuadraticPrinterFinalRL
open QuadraticPrinterFinalRL

theorem solution :
    ∃ (N : FieldData→ℕ→ℕ) (buildPM buildES : Str→Str),
      PolyTimeComputable buildPM ∧ PolyTimeComputable buildES ∧
      ∀ (D : FieldData) (k : ℕ),QuadraticCircuitRL.Ready D (N D k) ∧
        buildPM (D.encData++encNat k)=encNat (pmW D)++encLayer (pmCircuit D (N D k)) ∧
        buildES (D.encData++encNat k)=encNat (esW D)++encLayer (esCircuit D (N D k)) := by
  refine ⟨fun D k=>(loopVec (D.encData++encNat k)).length,buildPM,buildES,
    polyTime_of_automatic_str poly_buildPM,polyTime_of_automatic_str poly_buildES,?_⟩
  intro D k
  exact ⟨loop_ready D k,buildPM_encData D k,buildES_encData D k⟩
