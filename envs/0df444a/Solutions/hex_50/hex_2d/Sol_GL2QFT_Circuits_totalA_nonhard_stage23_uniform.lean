-- Prove2me | solution 1 for GL2QFT.Circuits.totalA_nonhard_stage23_uniform
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T21:02:56.036453+00:00
-- url     : https://prove2.me/submissions/c0f402fe-c23d-432d-b113-1b77f4d946ed
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_5a.hex_e5.Thm_GL2QFT_Circuits_stage_Dgate_uniform
import Theorems.hex_0c.hex_f8.Thm_GL2QFT_Circuits_sk_uniform_u2
import Theorems.hex_c4.hex_e0.Thm_GL2QFT_Circuits_uniformlyImplementsOn_controlled
import Theorems.hex_0b.hex_5c.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame
import Theorems.hex_4a.hex_58.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame_right
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_fb.hex_8a.Thm_GL2QFT_Circuits_uniformlyImplementsOn_mono

set_option autoImplicit false

noncomputable section

open Classical
open scoped ComplexConjugate Matrix

namespace GL2QFT_TotalANonHardStage23_Aux

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity QAlgorithms.LocalHamiltonian
open OAI.MetricKMedian.Binary
open Automatic

def U_q (D : FieldData) : Matrix (Qubits 1) (Qubits 1) ℂ :=
  Matrix.of fun i j =>
    let c : ℂ := (Real.sqrt ((D.q : ℝ) / ((D.q : ℝ) + 1)) : ℂ)
    let s : ℂ := (Real.sqrt (1 / ((D.q : ℝ) + 1)) : ℂ)
    match i 0, j 0 with
    | false, false => c
    | false, true => -s
    | true, false => s
    | true, true => c


/-! ### Section 2: Polynomial-time parsing, `U_q` approximation, and Stage 2+3 framing -/

lemma natBits_length_le_iff {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  induction n using Nat.binaryRec generalizing k with
  | zero => simp
  | bit b n ih =>
    by_cases h0 : n = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp [Nat.bit]
    · have hne : n = 0 → b = true := fun hn => by cases hb : b <;> simp_all
      rw [Nat.bits_append_bit n b hne, List.length_cons]
      cases k with
      | zero =>
        simp only [Nat.le_zero_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff,
          not_lt, pow_zero]
        cases b
        · simp only [Nat.bit, cond_false]
          exact Nat.pos_of_ne_zero fun hn => h0 ⟨by omega, rfl⟩
        · simp [Nat.bit]
      | succ k =>
        rw [Nat.add_le_add_iff_right, ih, Nat.pow_succ']
        cases b <;> simp [Nat.bit] <;> omega

lemma bits_length_sub_one_eq_clog2 {m : ℕ} (hm : 1 ≤ m) :
    (m - 1).bits.length = Nat.clog 2 m := by
  apply Nat.le_antisymm
  · rw [natBits_length_le_iff]
    have h := (Nat.clog_le_iff_le_pow (by decide) (x := m) (y := Nat.clog 2 m)).mp le_rfl
    omega
  · rw [Nat.clog_le_iff_le_pow (by decide)]
    have h := natBits_length_le_iff.mp (le_refl (m - 1).bits.length)
    omega

lemma natBits_add_length_le (x y : ℕ) :
    (x + y).bits.length ≤ x.bits.length + y.bits.length + 1 := by
  rw [natBits_length_le_iff, Nat.pow_add, Nat.pow_add, Nat.pow_one]
  have hx : x < 2 ^ x.bits.length := natBits_length_le_iff.mp le_rfl
  have hy : y < 2 ^ y.bits.length := natBits_length_le_iff.mp le_rfl
  have hpx : 1 ≤ 2 ^ x.bits.length := Nat.one_le_pow _ _ (by decide)
  have hpy : 1 ≤ 2 ^ y.bits.length := Nat.one_le_pow _ _ (by decide)
  nlinarith

lemma natBits_mul_length_le (x y : ℕ) :
    (x * y).bits.length ≤ x.bits.length + y.bits.length := by
  rw [natBits_length_le_iff, Nat.pow_add]
  have hx := natBits_length_le_iff.mp (le_refl x.bits.length)
  have hy := natBits_length_le_iff.mp (le_refl y.bits.length)
  exact Nat.mul_lt_mul_of_lt_of_lt hx hy

@[fun_prop]
lemma poly_natBits : Automatic.Poly Nat.bits :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

@[fun_prop]
lemma poly_natBits_comp {α : Type} [Automatic.Coding α] {f : α → ℕ} (hf : Automatic.Poly f) :
    Automatic.Poly (fun x => (f x).bits) := by
  rcases hf with ⟨Pf⟩; rcases poly_natBits with ⟨Pb⟩
  exact ⟨(Pf.comp Pb).congr _ (fun _ => rfl)⟩

@[fun_prop]
lemma poly_natBodd : Automatic.Poly Nat.bodd := ⟨PolyProgram.natOdd⟩

@[fun_prop]
lemma poly_natBodd_comp {α : Type} [Automatic.Coding α] {f : α → ℕ} (hf : Automatic.Poly f) :
    Automatic.Poly (fun x => (f x).bodd) := by
  rcases hf with ⟨Pf⟩
  exact ⟨(Pf.comp PolyProgram.natOdd).congr _ (fun _ => rfl)⟩

@[fun_prop]
lemma poly_listReverse {α : Type} [Automatic.Coding α] [Inhabited α] :
    Automatic.Poly (List.reverse : List α → List α) :=
  ⟨PolyProgram.listReverse Automatic.enc default⟩

@[fun_prop]
lemma poly_listReverse_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => (l x).reverse) := by
  rcases hl with ⟨Pl⟩
  exact ⟨(Pl.comp (PolyProgram.listReverse Automatic.enc default)).congr _ (fun _ => rfl)⟩

@[fun_prop]
lemma poly_list_indices_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => List.range (l x).length) := by
  rcases hl with ⟨Pl⟩
  rcases (Automatic.Poly.list_indices : Automatic.Poly fun xs : List β => List.range xs.length) with ⟨Pi⟩
  exact ⟨(Pl.comp Pi).congr _ (fun _ => rfl)⟩

def decodeBits (bs : List Bool) : ℕ :=
  bs.reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

@[fun_prop]
lemma poly_decodeBits : Automatic.Poly decodeBits := by
  have hstep : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) := by fun_prop
  have hfold : Automatic.Poly
      (fun x : List Bool × ℕ => List.foldl (fun acc b => 2 * acc + if b then 1 else 0) x.2 x.1) := by
    rcases hstep with ⟨Ps⟩
    refine ⟨PolyProgram.listFoldLinear Ps false 1 fun b a => ?_⟩
    have hstep_le : (2 * b + if a then 1 else 0).bits.length ≤ b.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have hb0 := natBits_length_le_iff.mp (le_refl b.bits.length)
      cases a <;> simp <;> omega
    exact hstep_le.trans (by
      change _ ≤ b.bits.length + 1 * (2 * (encodeBool a).length + 1)
      omega)
  have hrev : Automatic.Poly (fun bs : List Bool => bs.reverse) := by fun_prop
  have h0 : Automatic.Poly (fun _ : List Bool => (0 : ℕ)) := by fun_prop
  rcases hrev with ⟨Prev⟩; rcases h0 with ⟨P0⟩; rcases hfold with ⟨Pfold⟩
  exact ⟨((Prev.fanout P0).comp Pfold).congr _ (fun _ => rfl)⟩

@[fun_prop]
lemma poly_decodeBits_comp {α : Type} [Automatic.Coding α] {bs : α → List Bool} (hbs : Automatic.Poly bs) :
    Automatic.Poly (fun x => decodeBits (bs x)) := by
  rcases hbs with ⟨Pbs⟩; rcases poly_decodeBits with ⟨Pd⟩
  exact ⟨(Pbs.comp Pd).congr _ (fun _ => rfl)⟩

lemma decodeBits_bits (n : ℕ) : decodeBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h0 : n = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp [Nat.bit, decodeBits]
    · have hne : n = 0 → b = true := fun hn => by
        cases hb : b
        · exact absurd ⟨hn, hb⟩ h0
        · rfl
      simp only [decodeBits, Nat.bits_append_bit n b hne, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      change 2 * decodeBits n.bits + (if b then 1 else 0) = Nat.bit b n
      rw [ih]; cases b <;> simp [Nat.bit]

def prodList (as : List ℕ) : ℕ := as.foldl (· * ·) 1

@[fun_prop]
lemma poly_prodList : Automatic.Poly prodList := by
  have hop : Automatic.Poly (fun p : ℕ × ℕ => p.1 * p.2) := by fun_prop
  have hfold : Automatic.Poly (fun x : List ℕ × ℕ => List.foldl (· * ·) x.2 x.1) := by
    rcases hop with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop 0 1 fun b a => ?_⟩
    have hmul := natBits_mul_length_le b a
    exact hmul.trans (by change _ ≤ b.bits.length + 1 * (2 * a.bits.length + 1); omega)
  have hid : Automatic.Poly (fun as : List ℕ => as) := by fun_prop
  have h1 : Automatic.Poly (fun _ : List ℕ => (1 : ℕ)) := by fun_prop
  rcases hid with ⟨Pid⟩; rcases h1 with ⟨P1⟩; rcases hfold with ⟨Pfold⟩
  exact ⟨((Pid.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

@[fun_prop]
lemma poly_prodList_comp {α : Type} [Automatic.Coding α] {as : α → List ℕ} (has : Automatic.Poly as) :
    Automatic.Poly (fun x => prodList (as x)) := by
  rcases has with ⟨Pas⟩; rcases poly_prodList with ⟨Pp⟩
  exact ⟨(Pas.comp Pp).congr _ (fun _ => rfl)⟩

lemma prodList_replicate (n p : ℕ) : prodList (List.replicate n p) = p ^ n := by
  unfold prodList
  have h : ∀ (acc : ℕ), (List.replicate n p).foldl (· * ·) acc = acc * p ^ n := by
    intro acc
    induction n generalizing acc with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, pow_succ', mul_assoc]
  simpa using h 1

lemma encBin_length (m : ℕ) : (encBin m).length = 2 * m.bits.length + 2 := by
  simp only [encBin, List.length_append, List.length_cons, List.length_nil, List.length_flatMap]
  induction m.bits with
  | nil => simp
  | cons b tl ih => simp; omega

lemma flatMap_pair_length (bs : List Bool) :
    (bs.flatMap (fun β => [true, β])).length = 2 * bs.length := by
  induction bs with | nil => simp | cons _ _ ih => simp; omega

lemma flatMap_pair_getElem_even (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j]'(by rw [flatMap_pair_length]; omega) = true := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons hd tl ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using ih j (by simpa using hj)

lemma flatMap_pair_getElem_odd (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j + 1]'(by rw [flatMap_pair_length]; omega) = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons hd tl ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega] using ih j (by simpa using hj)

lemma encBin_getElem?_end (m : ℕ) :
    (encBin m)[2 * m.bits.length]? = some false := by
  simp only [encBin]
  rw [List.getElem?_append_right (by rw [flatMap_pair_length]), flatMap_pair_length, Nat.sub_self]
  rfl

lemma encBin_getElem_even {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j]'(by rw [encBin_length]; omega) = true := by
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact flatMap_pair_getElem_even m.bits j hj

lemma encBin_getElem_odd {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j + 1]'(by rw [encBin_length]; omega) = m.bits[j] := by
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact flatMap_pair_getElem_odd m.bits j hj

lemma encBin_getElem?_even {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j]? = some true := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega), encBin_getElem_even hj]

lemma encBin_getElem?_odd {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j + 1]? = some m.bits[j] := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega), encBin_getElem_odd hj]

def binEndAfter (xs : List Bool) (start : ℕ) : ℕ :=
  ((List.range xs.length).filter (fun i => decide (start ≤ i) && !Nat.bodd i && !xs[i]?.getD false)).head?.getD 0

@[fun_prop]
lemma poly_binEndAfter_pair : Automatic.Poly (fun p : List Bool × ℕ => binEndAfter p.1 p.2) := by
  unfold binEndAfter; fun_prop

@[fun_prop]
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

@[fun_prop]
lemma poly_parseBinFrom_pair : Automatic.Poly (fun p : List Bool × ℕ => parseBinFrom p.1 p.2) := by
  unfold parseBinFrom; fun_prop

@[fun_prop]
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
    List.filter_eq_nil_iff.mpr fun i hi => by
      rw [List.mem_range] at hi; simp [hpre i hi]
  rw [hnil, List.nil_append, List.filter_cons, hpE]
  rfl

lemma binEndAfter_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    binEndAfter (pre ++ encBin m ++ suf) pre.length = pre.length + 2 * m.bits.length := by
  rcases heven with ⟨s, hs⟩
  unfold binEndAfter
  have hlen : pre.length + 2 * m.bits.length < (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, encBin_length]; omega
  refine head?_filter_range _ hlen ?_ ?_
  · intro i hi
    by_cases hsi : i < pre.length
    · simp [show ¬ (pre.length ≤ i) by omega]
    · have him : i - pre.length < 2 * m.bits.length := by omega
      have hsub_len : i - pre.length < (encBin m).length := by rw [encBin_length]; omega
      by_cases hb : Nat.bodd i
      · simp [hb]
      · have hbi : Nat.bodd (i - pre.length) = false := by
          have hbe : Nat.bodd (2 * s) = false := by simp [Nat.bodd_mul]
          have hieq : i = 2 * s + (i - 2 * s) := by omega
          rw [hs] at *
          have hadd := congrArg Nat.bodd hieq
          rw [Nat.bodd_add, hbe] at hadd
          simp only [Bool.false_xor] at hadd
          rw [← hadd]; simpa using hb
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
    have hb : Nat.bodd (pre.length + 2 * m.bits.length) = false := by
      rw [hs, ← Nat.mul_add, Nat.bodd_mul]; simp
    have hget : (pre ++ encBin m ++ suf)[pre.length + 2 * m.bits.length]? = some false := by
      rw [List.append_assoc, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, List.getElem?_append_left hsub_len]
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
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) := by
        apply List.filter_congr
        intro i hi; rw [List.mem_range] at hi; simp [hi, show i < 2 * s + 2 * (k + 1) by omega]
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
      have hb_odd : Nat.bodd (2 * s + 2 * k + 1) = true := by rw [Nat.bodd_add, hb_even]; decide
      have hmid1 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          [2 * s + 2 * k + 1] := by
        simp [hb_even, hb_odd, show 2 * s ≤ 2 * s + 2 * k + 1 by omega,
          show 2 * s + 2 * k + 1 < 2 * s + 2 * (k + 1) by omega]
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
    · intro j hj1 _
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range]
      have hlt_sub : 2 * j + 1 < (encBin m).length := by rw [encBin_length]; omega
      have hget : (pre ++ encBin m ++ suf)[2 * s + 2 * j + 1]? = some m.bits[j] := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show 2 * s + 2 * j + 1 - pre.length = 2 * j + 1 by omega,
          List.getElem?_append_left hlt_sub]
        exact encBin_getElem?_odd hj1
      rw [hget, Option.getD_some]
  rw [hmap, decodeBits_bits]

lemma filter_range_lt_eq {N n : ℕ} (hn : n ≤ N) :
    (List.range N).filter (fun i => decide (i < n)) = List.range n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [List.range_add, List.filter_append]
  have h1 : (List.range n).filter (fun i => decide (i < n)) = List.range n :=
    List.filter_eq_self.mpr fun i hi => by rw [List.mem_range] at hi; simp [hi]
  have h2 : ((List.range d).map (n + ·)).filter (fun i => decide (i < n)) = [] :=
    List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp
  rw [h1, h2, List.append_nil]

def pRaw (xs : List Bool) : ℕ := parseBinFrom xs 0
def pEndRaw (xs : List Bool) : ℕ := binEndAfter xs 0
def rRaw (xs : List Bool) : ℕ := parseBinFrom xs (pEndRaw xs + 2)
def qRaw (xs : List Bool) : ℕ :=
  prodList (((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map (fun _ => pRaw xs))
def labWRaw (xs : List Bool) : ℕ := (qRaw xs * qRaw xs - 1).bits.length

@[fun_prop] lemma poly_pRaw : Automatic.Poly pRaw := by unfold pRaw; fun_prop
@[fun_prop] lemma poly_pEndRaw : Automatic.Poly pEndRaw := by unfold pEndRaw; fun_prop
@[fun_prop] lemma poly_rRaw : Automatic.Poly rRaw := by unfold rRaw; fun_prop
@[fun_prop] lemma poly_qRaw : Automatic.Poly qRaw := by unfold qRaw; fun_prop
@[fun_prop] lemma poly_labWRaw : Automatic.Poly labWRaw := by unfold labWRaw; fun_prop

lemma flatMap_encBin_length_ge (l : List ℕ) (f : ℕ → ℕ) :
    2 * l.length ≤ (l.flatMap (fun j => encBin (f j))).length := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, encBin_length]; omega

lemma encData_eq_encBin_p_r (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBin D.p ++ encBin D.r ++ suf := by
  unfold FieldData.encData; simp only [List.append_assoc]; exact ⟨_, rfl⟩

lemma encData_length_ge_r (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h2 := flatMap_encBin_length_ge (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  simp only [List.length_append, List.length_range] at *; omega

lemma pRaw_encData_gen (D : FieldData) (tail : List Bool) : pRaw (D.encData ++ tail) = D.p := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pRaw
  have h : D.encData ++ tail = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ tail) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; exact parseBinFrom_eq [] D.p (encBin D.r ++ suf ++ tail) ⟨0, rfl⟩

lemma pEndRaw_encData_gen (D : FieldData) (tail : List Bool) :
    pEndRaw (D.encData ++ tail) = 2 * D.p.bits.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pEndRaw
  have h : D.encData ++ tail = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ tail) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; simpa using binEndAfter_eq [] D.p (encBin D.r ++ suf ++ tail) ⟨0, rfl⟩

lemma rRaw_encData_gen (D : FieldData) (tail : List Bool) : rRaw (D.encData ++ tail) = D.r := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold rRaw; rw [pEndRaw_encData_gen D tail]
  have hpre : (encBin D.p).length = 2 * D.p.bits.length + 2 := encBin_length D.p
  have h : D.encData ++ tail = encBin D.p ++ encBin D.r ++ (suf ++ tail) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h, ← hpre]
  exact parseBinFrom_eq (encBin D.p) D.r (suf ++ tail) ⟨D.p.bits.length + 1, by rw [hpre]; omega⟩

lemma qRaw_encData_gen (D : FieldData) (tail : List Bool) : qRaw (D.encData ++ tail) = D.q := by
  unfold qRaw; rw [rRaw_encData_gen, pRaw_encData_gen]
  have hr : D.r ≤ (D.encData ++ tail).length := (encData_length_ge_r D).trans (by simp)
  rw [filter_range_lt_eq hr]
  have hrep : (List.range D.r).map (fun _ => D.p) = List.replicate D.r D.p := by
    apply List.ext_getElem <;> simp
  rw [hrep, prodList_replicate]; rfl

lemma labWRaw_encData_gen (D : FieldData) (tail : List Bool) : labWRaw (D.encData ++ tail) = D.labW := by
  unfold labWRaw FieldData.labW; rw [qRaw_encData_gen, ← sq]
  have hq : 1 ≤ D.q ^ 2 := by have := D.one_lt_q; nlinarith
  exact bits_length_sub_one_eq_clog2 hq

lemma encData_ends_false (D : FieldData) : ∃ pre : List Bool, D.encData = pre ++ [false] := by
  unfold FieldData.encData
  obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le D.hr
  have hr_eq : D.r = r' + 1 := by omega
  have hrange2 : List.range 2 = [0, 1] := rfl
  have hr_range : List.range D.r = List.range r' ++ [r'] := by rw [hr_eq, List.range_succ]
  set f := fun j l => encBin (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff j) l)
  have hflat : ((List.range 2).flatMap fun j => (List.range D.r).flatMap fun l => f j l) =
      ((List.range r').flatMap (f 0) ++ f 0 r') ++ ((List.range r').flatMap (f 1) ++ f 1 r') := by
    rw [hrange2, hr_range]
    simp [List.flatMap_append]
  have hend : ∃ pre', f 1 r' = pre' ++ [false] := by
    dsimp [f, encBin]
    exact ⟨(D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff 1) r').bits.flatMap
      (fun β => [true, β]) ++ [false], by simp [List.append_assoc]⟩
  rcases hend with ⟨pre', hpre'⟩
  rw [hflat, hpre']
  simp only [← List.append_assoc]
  exact ⟨_, rfl⟩

def trailingOnesBeforeLast (xs : List Bool) : ℕ :=
  ((List.range xs.reverse.tail.length).filter (fun i => !xs.reverse.tail[i]?.getD true)).head?.getD 0

@[fun_prop]
lemma poly_trailingOnesBeforeLast : Automatic.Poly trailingOnesBeforeLast := by
  unfold trailingOnesBeforeLast; fun_prop

lemma trailingOnesBeforeLast_eq (D : FieldData) (b : ℕ) :
    trailingOnesBeforeLast (D.encData ++ encNat b) = b := by
  obtain ⟨pre, hpre⟩ := encData_ends_false D
  unfold trailingOnesBeforeLast
  have hrev : (D.encData ++ encNat b).reverse.tail =
      List.replicate b true ++ [false] ++ pre.reverse := by
    simp only [hpre, encNat, List.reverse_append, List.reverse_replicate]
    simp [List.append_assoc]
  rw [hrev]
  have hb_lt : b < (List.replicate b true ++ [false] ++ pre.reverse).length := by
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  refine head?_filter_range _ hb_lt ?_ ?_
  · intro i hi
    rw [List.append_assoc, List.getElem?_append_left (by simpa using hi)]
    rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_replicate]
    rfl
  · rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
    rfl

def pow2Bounded (xs : List Bool) (j : ℕ) : ℕ :=
  ((List.range xs.length).filter (fun i => decide (i < j))).foldl (fun acc _ => 2 * acc) 1

@[fun_prop]
lemma poly_pow2Bounded_pair : Automatic.Poly (fun p : List Bool × ℕ => pow2Bounded p.1 p.2) := by
  have hstep : Automatic.Poly (fun p : ℕ × ℕ => 2 * p.1) := by fun_prop
  have hfold : Automatic.Poly (fun x : List ℕ × ℕ => List.foldl (fun acc _ => 2 * acc) x.2 x.1) := by
    rcases hstep with ⟨Ps⟩
    refine ⟨PolyProgram.listFoldLinear Ps 0 1 fun b a => ?_⟩
    have h2 : (2 * b).bits.length ≤ b.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have hb0 := natBits_length_le_iff.mp (le_refl b.bits.length)
      omega
    exact h2.trans (by change _ ≤ b.bits.length + 1 * (2 * a.bits.length + 1); omega)
  have hlist : Automatic.Poly (fun p : List Bool × ℕ =>
      (List.range p.1.length).filter (fun i => decide (i < p.2))) := by fun_prop
  have h1 : Automatic.Poly (fun _ : List Bool × ℕ => (1 : ℕ)) := by fun_prop
  rcases hlist with ⟨Pl⟩; rcases h1 with ⟨P1⟩; rcases hfold with ⟨Pf⟩
  exact ⟨((Pl.fanout P1).comp Pf).congr _ (fun _ => rfl)⟩

@[fun_prop]
lemma poly_pow2Bounded_comp {α : Type} [Automatic.Coding α]
    {xs : α → List Bool} {j : α → ℕ} (hxs : Automatic.Poly xs) (hj : Automatic.Poly j) :
    Automatic.Poly (fun x => pow2Bounded (xs x) (j x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hj with ⟨Pj⟩; rcases poly_pow2Bounded_pair with ⟨Pp⟩
  exact ⟨((Pxs.fanout Pj).comp Pp).congr _ (fun _ => rfl)⟩

lemma pow2Bounded_eq (xs : List Bool) (j : ℕ) (hj : j ≤ xs.length) :
    pow2Bounded xs j = 2 ^ j := by
  unfold pow2Bounded
  rw [filter_range_lt_eq hj]
  have h : ∀ (l : List ℕ) (acc : ℕ), l.foldl (fun acc _ => 2 * acc) acc = acc * 2 ^ l.length := by
    intro l acc
    induction l generalizing acc with
    | nil => simp
    | cons a tl ih => rw [List.foldl_cons, ih, List.length_cons, pow_succ']; ring
  rw [h, List.length_range, one_mul]

def powsDesc (xs : List Bool) (b : ℕ) : List ℕ :=
  (((List.range xs.length).filter (fun i => decide (i < b + 1))).map (pow2Bounded xs)).reverse

@[fun_prop]
lemma poly_powsDesc : Automatic.Poly (fun p : List Bool × ℕ => powsDesc p.1 p.2) := by
  unfold powsDesc; fun_prop

@[fun_prop]
lemma poly_powsDesc_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {b : α → ℕ}
    (hxs : Automatic.Poly xs) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => powsDesc (xs x) (b x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hb with ⟨Pb⟩; rcases poly_powsDesc with ⟨Pp⟩
  exact ⟨((Pxs.fanout Pb).comp Pp).congr _ (fun _ => rfl)⟩

def sqrtStep (ans : ℕ) (pdt : ℕ × ℕ × ℕ) : ℕ :=
  if (ans + pdt.1) * (ans + pdt.1) * pdt.2.1 ≤ pdt.2.2 then ans + pdt.1 else ans

def approxSqrtBounded (xs : List Bool) (b target d : ℕ) : ℕ :=
  ((powsDesc xs b).map (fun p => (p, d, target))).foldl sqrtStep 0

@[fun_prop]
lemma poly_approxSqrtBounded :
    Automatic.Poly (fun q : (List Bool × ℕ) × (ℕ × ℕ) => approxSqrtBounded q.1.1 q.1.2 q.2.1 q.2.2) := by
  have hstep : Automatic.Poly (fun q : ℕ × (ℕ × ℕ × ℕ) => sqrtStep q.1 q.2) := by
    unfold sqrtStep; fun_prop
  have hfold : Automatic.Poly (fun x : List (ℕ × ℕ × ℕ) × ℕ => x.1.foldl sqrtStep x.2) := by
    rcases hstep with ⟨Ps⟩
    refine ⟨PolyProgram.listFoldLinear Ps (0, 0, 0) 1 fun b a => ?_⟩
    dsimp only [sqrtStep]
    by_cases hcond : (b + a.1) * (b + a.1) * a.2.1 ≤ a.2.2
    · rw [if_pos hcond]
      have hadd := natBits_add_length_le b a.1
      have hlen_a : a.1.bits.length ≤ (Automatic.enc a).length := by
        change a.1.bits.length ≤ (encodePair Automatic.enc Automatic.enc a).length
        rw [encodePair_length]
        change a.1.bits.length ≤ 2 * a.1.bits.length + 1 + (Automatic.enc a.2).length
        omega
      change (b + a.1).bits.length ≤ b.bits.length + 1 * (2 * (Automatic.enc a).length + 1)
      omega
    · rw [if_neg hcond]
      change b.bits.length ≤ b.bits.length + 1 * (2 * (Automatic.enc a).length + 1)
      omega
  have hlist : Automatic.Poly (fun q : (List Bool × ℕ) × (ℕ × ℕ) =>
      (powsDesc q.1.1 q.1.2).map (fun p => (p, q.2.2, q.2.1))) := by fun_prop
  have h0 : Automatic.Poly (fun _ : (List Bool × ℕ) × (ℕ × ℕ) => (0 : ℕ)) := by fun_prop
  rcases hlist with ⟨Pl⟩; rcases h0 with ⟨P0⟩; rcases hfold with ⟨Pf⟩
  exact ⟨((Pl.fanout P0).comp Pf).congr _ (fun _ => rfl)⟩

@[fun_prop]
lemma poly_approxSqrtBounded_comp {α : Type} [Automatic.Coding α]
    {xs : α → List Bool} {b target d : α → ℕ}
    (hxs : Automatic.Poly xs) (hb : Automatic.Poly b)
    (ht : Automatic.Poly target) (hd : Automatic.Poly d) :
    Automatic.Poly (fun x => approxSqrtBounded (xs x) (b x) (target x) (d x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hb with ⟨Pb⟩; rcases ht with ⟨Pt⟩; rcases hd with ⟨Pd⟩
  rcases poly_approxSqrtBounded with ⟨Pa⟩
  exact ⟨(((Pxs.fanout Pb).fanout (Pt.fanout Pd)).comp Pa).congr _ (fun _ => rfl)⟩

lemma sqrtStep_fold_bound (target d : ℕ) (k ans : ℕ)
    (hlo : ans ^ 2 * d ≤ target) (hhi : target < (ans + 2 ^ (k + 1)) ^ 2 * d) :
    let r := (((((List.range (k + 1)).map (fun j => 2 ^ j)).reverse).map
      (fun p => (p, d, target))).foldl sqrtStep ans)
    r ^ 2 * d ≤ target ∧ target < (r + 1) ^ 2 * d := by
  induction k generalizing ans with
  | zero =>
    rw [zero_add, List.range_one]
    simp only [List.map_cons, List.map_nil, List.reverse_singleton,
      List.foldl_cons, List.foldl_nil, pow_zero, sqrtStep]
    by_cases h : (ans + 1) * (ans + 1) * d ≤ target
    · rw [if_pos h]
      refine ⟨by simpa [sq] using h, ?_⟩
      simpa [add_assoc, show (1 : ℕ) + 1 = 2 by rfl] using hhi
    · rw [if_neg h]
      refine ⟨hlo, ?_⟩
      have hlt : target < (ans + 1) * (ans + 1) * d := Nat.lt_of_not_ge h
      simpa [sq] using hlt
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.reverse_append, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.reverse_singleton,
      List.foldl_cons, List.foldl_nil, sqrtStep]
    by_cases h : (ans + 2 ^ (k + 1)) * (ans + 2 ^ (k + 1)) * d ≤ target
    · rw [if_pos h]
      refine ih (ans + 2 ^ (k + 1)) (by simpa [sq] using h) ?_
      have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ']; ring
      rw [add_assoc, ← hpow]
      exact hhi
    · rw [if_neg h]
      exact ih ans hlo (by simpa [sq] using Nat.lt_of_not_ge h)

lemma approxSqrtBounded_spec (D : FieldData) (b n : ℕ) (hn : n ≤ D.q) :
    let r := approxSqrtBounded (D.encData ++ encNat b) b (n * (2 ^ b) ^ 2) (D.q + 1)
    r ^ 2 * (D.q + 1) ≤ n * (2 ^ b) ^ 2 ∧ n * (2 ^ b) ^ 2 < (r + 1) ^ 2 * (D.q + 1) := by
  have hb1 : b + 1 ≤ (D.encData ++ encNat b).length := by
    obtain ⟨pre, hpre⟩ := encData_ends_false D
    simp only [List.length_append, encNat, List.length_replicate, hpre, List.length_cons, List.length_nil]
    omega
  have hpows : powsDesc (D.encData ++ encNat b) b =
      ((List.range (b + 1)).map (fun j => 2 ^ j)).reverse := by
    unfold powsDesc
    rw [filter_range_lt_eq hb1]
    refine congrArg List.reverse (List.ext_getElem (by simp) fun j hj1 _ => ?_)
    simp only [List.length_map, List.length_range] at hj1
    simp only [List.getElem_map, List.getElem_range]
    exact pow2Bounded_eq _ j (by omega)
  unfold approxSqrtBounded
  rw [hpows]
  refine sqrtStep_fold_bound (n * (2 ^ b) ^ 2) (D.q + 1) b 0 (by simp) ?_
  have h4 : (2 ^ (b + 1)) ^ 2 = 4 * (2 ^ b) ^ 2 := by rw [pow_succ']; ring
  have hpos : 0 < (2 ^ b) ^ 2 := by positivity
  rw [zero_add, h4]
  nlinarith

lemma sqrt_div_error_of_nat_bounds (n d b r : ℕ) (hd : 0 < d)
    (hlo : r ^ 2 * d ≤ n * (2 ^ b) ^ 2) (hhi : n * (2 ^ b) ^ 2 < (r + 1) ^ 2 * d) :
    |Real.sqrt ((n : ℝ) / (d : ℝ)) - (r : ℝ) / (2 : ℝ) ^ b| ≤ (1 / 2 : ℝ) ^ b := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hlo_r : ((r : ℝ) / (2 : ℝ) ^ b) ^ 2 ≤ (n : ℝ) / (d : ℝ) := by
    have h1 : (r : ℝ) ^ 2 * (d : ℝ) ≤ (n : ℝ) * ((2 : ℝ) ^ b) ^ 2 := by exact_mod_cast hlo
    rw [div_pow, div_le_div_iff₀ (by positivity) hd_pos]
    nlinarith
  have hhi_r : (n : ℝ) / (d : ℝ) < (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ b) ^ 2 := by
    have h1 : (n : ℝ) * ((2 : ℝ) ^ b) ^ 2 < ((r + 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) := by exact_mod_cast hhi
    rw [div_pow, div_lt_div_iff₀ hd_pos (by positivity)]
    nlinarith
  have h1 : (r : ℝ) / (2 : ℝ) ^ b ≤ Real.sqrt ((n : ℝ) / (d : ℝ)) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr hlo_r
  have h2 : Real.sqrt ((n : ℝ) / (d : ℝ)) < ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ b :=
    Real.sqrt_lt' (by positivity) |>.mpr hhi_r
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  have hsub : ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ b - (r : ℝ) / (2 : ℝ) ^ b = (1 / 2 : ℝ) ^ b := by
    push_cast; rw [one_div, inv_pow]; ring
  linarith

lemma poly_app {α : Type} [Automatic.Coding α] {f g : α → Str}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) : Automatic.Poly (fun x => f x ++ g x) := by
  rcases hf with ⟨Pf⟩; rcases hg with ⟨Pg⟩
  rcases (Automatic.Poly.list_append : Automatic.Poly fun p : Str × Str => p.1 ++ p.2) with ⟨Pap⟩
  exact ⟨((Pf.fanout Pg).comp Pap).congr _ (fun _ => rfl)⟩

def encPosRaw (n : ℕ) : List Bool :=
  [false] ++ (n.bits.flatMap (fun β => [true, β])) ++ [false, false]

def encNegRaw (n : ℕ) : List Bool :=
  (if n = 0 then [false] else [true]) ++ (n.bits.flatMap (fun β => [true, β])) ++ [false, false]

@[fun_prop]
lemma poly_encPosRaw : Automatic.Poly encPosRaw := by
  unfold encPosRaw; fun_prop

@[fun_prop]
lemma poly_encNegRaw : Automatic.Poly encNegRaw := by
  have hc : Automatic.Poly (fun n : ℕ => if n = 0 then ([false] : List Bool) else [true]) := by
    have hd : Automatic.Poly (fun n : ℕ => if decide (n = 0) then ([false] : List Bool) else [true]) := by fun_prop
    simpa only [decide_eq_true_eq] using hd
  have hb : Automatic.Poly (fun n : ℕ => n.bits.flatMap (fun β => [true, β])) := by fun_prop
  have ht : Automatic.Poly (fun _ : ℕ => ([false, false] : List Bool)) := by fun_prop
  change Automatic.Poly (fun n : ℕ => (if n = 0 then [false] else [true]) ++ (n.bits.flatMap (fun β => [true, β])) ++ [false, false])
  exact poly_app (poly_app hc hb) ht

def u2Kc (xs : List Bool) : ℕ :=
  approxSqrtBounded xs (trailingOnesBeforeLast xs)
    (qRaw xs * (pow2Bounded xs (trailingOnesBeforeLast xs) * pow2Bounded xs (trailingOnesBeforeLast xs)))
    (qRaw xs + 1)

def u2Ks (xs : List Bool) : ℕ :=
  approxSqrtBounded xs (trailingOnesBeforeLast xs)
    (1 * (pow2Bounded xs (trailingOnesBeforeLast xs) * pow2Bounded xs (trailingOnesBeforeLast xs)))
    (qRaw xs + 1)

def u2Builder (xs : List Bool) : List Bool :=
  encPosRaw (u2Kc xs) ++ encPosRaw 0 ++ encNegRaw (u2Ks xs) ++ encPosRaw 0 ++
    encPosRaw (u2Ks xs) ++ encPosRaw 0 ++ encPosRaw (u2Kc xs) ++ encPosRaw 0

lemma poly_u2Kc : Automatic.Poly u2Kc := by unfold u2Kc; fun_prop
lemma poly_u2Ks : Automatic.Poly u2Ks := by unfold u2Ks; fun_prop

lemma poly_u2Builder : Automatic.Poly u2Builder := by
  have hkc : Automatic.Poly (fun xs => encPosRaw (u2Kc xs)) := poly_encPosRaw.comp poly_u2Kc
  have hksP : Automatic.Poly (fun xs => encPosRaw (u2Ks xs)) := poly_encPosRaw.comp poly_u2Ks
  have hksN : Automatic.Poly (fun xs => encNegRaw (u2Ks xs)) := poly_encNegRaw.comp poly_u2Ks
  have h0 : Automatic.Poly (fun _ : List Bool => encPosRaw 0) := by fun_prop
  unfold u2Builder
  exact poly_app (poly_app (poly_app (poly_app (poly_app (poly_app (poly_app hkc h0) hksN) h0) hksP) h0) hkc) h0

lemma sum_qubits1 {α : Type*} [AddCommMonoid α] (f : Qubits 1 → α) :
    ∑ q : Qubits 1, f q = f (fun _ => false) + f (fun _ => true) := by
  let e : Qubits 1 ≃ Bool := ⟨fun q => q 0, fun b _ => b,
    fun q => by funext i; fin_cases i; rfl, fun _ => rfl⟩
  rw [Fintype.sum_equiv e f (fun b => f (fun _ => b)) (fun q => by
    dsimp [e]; congr 1; funext i; fin_cases i; rfl)]
  rw [Fintype.sum_bool, add_comm]

lemma qubits1_cases (q : Qubits 1) : q = (fun _ => false) ∨ q = (fun _ => true) := by
  cases h : q 0
  · left; funext i; fin_cases i; exact h
  · right; funext i; fin_cases i; exact h

lemma U_q_unitary (D : FieldData) : U_q D ∈ Matrix.unitaryGroup (Qubits 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Matrix.one_apply, sum_qubits1]
  have hq : (0 : ℝ) < (D.q : ℝ) + 1 := by positivity
  have hc2 : (Real.sqrt ((D.q : ℝ) / ((D.q : ℝ) + 1))) ^ 2 = (D.q : ℝ) / ((D.q : ℝ) + 1) :=
    Real.sq_sqrt (by positivity)
  have hs2 : (Real.sqrt (1 / ((D.q : ℝ) + 1))) ^ 2 = 1 / ((D.q : ℝ) + 1) :=
    Real.sq_sqrt (by positivity)
  rcases qubits1_cases i with rfl | rfl <;> rcases qubits1_cases j with rfl | rfl <;>
    simp only [U_q, Matrix.of_apply, map_neg, Complex.conj_ofReal]
  · simp only [↓reduceIte]
    norm_cast
    push_cast
    nlinarith [hc2, hs2, show (D.q : ℝ) / ((D.q : ℝ) + 1) + 1 / ((D.q : ℝ) + 1) = 1 by
      field_simp [hq.ne']]
  · rw [if_neg (fun h => by simpa using congrFun h 0)]; ring
  · rw [if_neg (fun h => by simpa using congrFun h 0)]; ring
  · simp only [↓reduceIte]
    norm_cast
    push_cast
    nlinarith [hc2, hs2, show (D.q : ℝ) / ((D.q : ℝ) + 1) + 1 / ((D.q : ℝ) + 1) = 1 by
      field_simp [hq.ne']]

lemma U_q_approx : IsPolyApproxU2 (fun _ => True) U_q := by
  refine ⟨u2Builder, ?_, ?_⟩
  · rcases poly_u2Builder with ⟨P⟩
    exact ⟨((BooleanLists.packProgram.comp P).comp BooleanLists.unpackProgram).stock⟩
  · intro D _ b
    have hb_len : b ≤ (D.encData ++ encNat b).length := by
      simp only [List.length_append, encNat, List.length_replicate, List.length_cons, List.length_nil]
      omega
    set xs := D.encData ++ encNat b
    have htb : trailingOnesBeforeLast xs = b := trailingOnesBeforeLast_eq D b
    have hqraw : qRaw xs = D.q := qRaw_encData_gen D (encNat b)
    have hpow : pow2Bounded xs b = 2 ^ b := pow2Bounded_eq xs b hb_len
    set kc := approxSqrtBounded xs b (D.q * (2 ^ b) ^ 2) (D.q + 1)
    set ks := approxSqrtBounded xs b (1 * (2 ^ b) ^ 2) (D.q + 1)
    let a : Qubits 1 → Qubits 1 → ℤ × ℤ := fun i j =>
      match i 0, j 0 with
      | false, false => ((kc : ℤ), 0)
      | false, true => (-(ks : ℤ), 0)
      | true, false => ((ks : ℤ), 0)
      | true, true => ((kc : ℤ), 0)
    refine ⟨a, ?_, ?_⟩
    · have hc_val : u2Kc xs = kc := by
        unfold u2Kc; rw [htb, hqraw, hpow, ← sq]
      have hs_val : u2Ks xs = ks := by
        unfold u2Ks; rw [htb, hqraw, hpow, ← sq]
      unfold u2Builder
      rw [hc_val, hs_val]
      have hencP : ∀ n : ℕ, encSignedNat (n : ℤ) = encPosRaw n := fun n => by
        simp [encSignedNat, encPosRaw, encBin, show ¬((n : ℤ) < 0) by omega]
      have henc0 : encSignedNat (0 : ℤ) = encPosRaw 0 := hencP 0
      have hencN : ∀ n : ℕ, encSignedNat (-(n : ℤ)) = encNegRaw n := fun n => by
        by_cases hn : n = 0
        · subst hn; simp [encSignedNat, encNegRaw, encBin]
        · simp [encSignedNat, encNegRaw, encBin, hn, Nat.pos_of_ne_zero hn]
      simp only [encU2Approx, encDyadicC, a, henc0, hencP, hencN, List.append_assoc]
    · have hkc := approxSqrtBounded_spec D b D.q le_rfl
      have hks := approxSqrtBounded_spec D b 1 (by have := D.one_lt_q; omega)
      have err_kc := sqrt_div_error_of_nat_bounds D.q (D.q + 1) b kc (by omega) hkc.1 hkc.2
      have err_ks := sqrt_div_error_of_nat_bounds 1 (D.q + 1) b ks (by omega) hks.1 hks.2
      intro i j
      rcases qubits1_cases i with rfl | rfl <;> rcases qubits1_cases j with rfl | rfl <;>
        simp only [U_q, Matrix.of_apply, dyadicC, a, Int.cast_zero, Int.cast_neg, Int.cast_natCast,
          zero_div, Complex.ofReal_zero, zero_mul, add_zero]
      · rw [congrArg norm (show _ =
            ((Real.sqrt ((D.q : ℝ) / ((D.q + 1 : ℕ) : ℝ)) - (kc : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ) by
          push_cast; ring), Complex.norm_real]
        exact err_kc
      · rw [congrArg norm (show _ =
            -((Real.sqrt ((1 : ℕ) / ((D.q + 1 : ℕ) : ℝ)) - (ks : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ) by
          push_cast; ring), norm_neg, Complex.norm_real]
        exact err_ks
      · rw [congrArg norm (show _ =
            ((Real.sqrt ((1 : ℕ) / ((D.q + 1 : ℕ) : ℝ)) - (ks : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ) by
          push_cast; ring), Complex.norm_real]
        exact err_ks
      · rw [congrArg norm (show _ =
            ((Real.sqrt ((D.q : ℝ) / ((D.q + 1 : ℕ) : ℝ)) - (kc : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ) by
          push_cast; ring), Complex.norm_real]
        exact err_kc

/-! ### Section 2b: Stage 2 + Stage 3 framing and restriction to `PostDom` -/

lemma two_le_labW (D : FieldData) : 2 ≤ D.labW := by
  by_contra hlt
  have hle : Nat.clog 2 (D.q ^ 2) ≤ 1 := by unfold FieldData.labW at hlt; omega
  have hpow := (Nat.clog_le_iff_le_pow (by decide)).mp hle
  have hq := D.one_lt_q
  nlinarith

lemma four_le_labW (D : FieldData) (hq : 2 < D.q) : 4 ≤ D.labW := by
  by_contra hlt
  have hle : Nat.clog 2 (D.q ^ 2) ≤ 3 := by unfold FieldData.labW at hlt; omega
  have hpow := (Nat.clog_le_iff_le_pow (by decide)).mp hle
  nlinarith

lemma packNat_inj {m W : ℕ} {v₁ v₂ : Fin m → ℕ}
    (hv₁ : ∀ i, v₁ i < 2 ^ W) (hv₂ : ∀ i, v₂ i < 2 ^ W)
    (h : packNat m W v₁ = packNat m W v₂) : v₁ = v₂ := by
  funext i
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < W
  · have hW : 0 < W := by omega
    have hlt : i.val * W + k < m * W := by
      calc i.val * W + k < i.val * W + W := by omega
        _ = (i.val + 1) * W := by ring
        _ ≤ m * W := Nat.mul_le_mul_right W i.isLt
    have hbit := congrFun h ⟨i.val * W + k, hlt⟩
    simp only [packNat] at hbit
    have hdiv : (i.val * W + k) / W = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt hk, Nat.add_zero]
    have hmod : (i.val * W + k) % W = k := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    have hidx : (⟨(i.val * W + k) / W, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hlt)⟩ : Fin m) = i :=
      Fin.ext hdiv
    rw [hidx, hmod] at hbit
    exact hbit
  · have hle : W ≤ k := by omega
    have hpow : 2 ^ W ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hle
    rw [Nat.testBit_lt_two_pow ((hv₁ i).trans_le hpow),
        Nat.testBit_lt_two_pow ((hv₂ i).trans_le hpow)]

lemma q_sq_le_two_pow_labW (D : FieldData) : D.q ^ 2 ≤ 2 ^ D.labW := by
  unfold FieldData.labW
  exact (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl

lemma append_castAdd {m n : ℕ} (u : Qubits m) (v : Qubits n) (i : Fin m) :
    Fin.append u v (Fin.castAdd n i) = u i :=
  Fin.append_left u v i

lemma append_natAdd {m n : ℕ} (u : Qubits m) (v : Qubits n) (j : Fin n) :
    Fin.append u v (Fin.natAdd m j) = v j :=
  Fin.append_right u v j

lemma gammaInCode_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective D.gammaInCode := by
  have : NeZero (D.q - 1) := ⟨by omega⟩
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := q_sq_le_two_pow_labW D
  have hq_lt : D.q < 2 ^ D.labW := by nlinarith
  intro x₁ x₂ hx
  have hleft : packNat 1 D.labW ![x₁.1.val] = packNat 1 D.labW ![x₂.1.val] := by
    funext i
    have hi := congrFun hx (Fin.castAdd ((D.r + 1) * D.labW) i)
    dsimp only [FieldData.gammaInCode] at hi
    rwa [append_castAdd, append_castAdd] at hi
  have h1 : x₁.1 = x₂.1 := by
    have hv := packNat_inj
      (fun j => by fin_cases j; exact (ZMod.val_lt x₁.1).trans (by omega))
      (fun j => by fin_cases j; exact (ZMod.val_lt x₂.1).trans (by omega)) hleft
    exact ZMod.val_injective _ (congrFun hv 0)
  have hright : D.tagCode (D.xEmb x₁.2) = D.tagCode (D.xEmb x₂.2) := by
    funext i
    have hi := congrFun hx (Fin.natAdd (1 * D.labW) i)
    dsimp only [FieldData.gammaInCode] at hi
    rwa [append_natAdd, append_natAdd] at hi
  have h2 : x₁.2 = x₂.2 := by
    rcases x₁ with ⟨γ₁, c₁⟩
    rcases x₂ with ⟨γ₂, c₂⟩
    dsimp only at h1 hright ⊢
    cases c₁ with
    | none =>
      cases c₂ with
      | none => rfl
      | some δ₂ =>
        exfalso
        have h0 := congrFun hright ⟨0, by have := two_le_labW D; have := D.hr; nlinarith⟩
        simp only [FieldData.tagCode, FieldData.xEmb, packNat] at h0
        have hd0 : 0 / D.labW = 0 := Nat.zero_div _
        have hm0 : 0 % D.labW = 0 := Nat.zero_mod _
        simp [hd0, hm0] at h0
    | some δ₁ =>
      cases c₂ with
      | none =>
        exfalso
        have h0 := congrFun hright ⟨0, by have := two_le_labW D; have := D.hr; nlinarith⟩
        simp only [FieldData.tagCode, FieldData.xEmb, packNat] at h0
        have hd0 : 0 / D.labW = 0 := Nat.zero_div _
        have hm0 : 0 % D.labW = 0 := Nat.zero_mod _
        simp [hd0, hm0] at h0
      | some δ₂ =>
        dsimp only [FieldData.tagCode, FieldData.xEmb] at hright
        have hv := packNat_inj
          (fun j => by
            split_ifs
            · exact lt_of_lt_of_le (by decide : 1 < 4) (by nlinarith)
            · exact (ZMod.val_lt δ₁).trans (by omega)
            · positivity)
          (fun j => by
            split_ifs
            · exact lt_of_lt_of_le (by decide : 1 < 4) (by nlinarith)
            · exact (ZMod.val_lt δ₂).trans (by omega)
            · positivity)
          hright
        have hj1 := congrFun hv ⟨1, by have := D.hr; omega⟩
        simp only at hj1
        exact congrArg some (ZMod.val_injective _ hj1)
  exact Prod.ext h1 h2

lemma birrFields_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective (birrFields D) := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  intro x₁ x₂ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  cases x₁ with
  | inl a₁ =>
    cases x₂ with
    | inl a₂ =>
      simp only [birrFields, Matrix.cons_val_one, Matrix.cons_val_zero] at h1 h2
      exact congrArg Sum.inl (Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2))
    | inr γ₂ => simp [birrFields] at h0
  | inr γ₁ =>
    cases x₂ with
    | inl a₂ => simp [birrFields] at h0
    | inr γ₂ =>
      simp only [birrFields, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      exact congrArg Sum.inr (ZMod.val_injective _ h1)

lemma irrFields_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective D.irrFields := by
  have : NeZero (D.q - 1) := ⟨by omega⟩
  have h9 : 9 ≤ D.q ^ 2 := by nlinarith
  have hqsq : D.q ^ 2 - 1 ≠ 0 := by omega
  have : NeZero (D.q ^ 2 - 1) := ⟨hqsq⟩
  intro μ₁ μ₂ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  cases μ₁ with
  | inl α₁ =>
    cases μ₂ with
    | inl α₂ => simp [FieldData.irrFields] at h1; exact congrArg Sum.inl (ZMod.val_injective _ h1)
    | inr μ₂' => rcases μ₂' with _ | _ | _ <;> simp [FieldData.irrFields] at h0
  | inr μ₁' =>
    cases μ₁' with
    | inl α₁ =>
      cases μ₂ with
      | inl _ => simp [FieldData.irrFields] at h0
      | inr μ₂' =>
        cases μ₂' with
        | inl α₂ => simp [FieldData.irrFields] at h1; exact congrArg (Sum.inr ∘ Sum.inl) (ZMod.val_injective _ h1)
        | inr μ₂'' => rcases μ₂'' with _ | _ <;> simp [FieldData.irrFields] at h0
    | inr μ₁'' =>
      cases μ₁'' with
      | inl ab₁ =>
        cases μ₂ with
        | inl _ => simp [FieldData.irrFields] at h0
        | inr μ₂' =>
          cases μ₂' with
          | inl _ => simp [FieldData.irrFields] at h0
          | inr μ₂'' =>
            cases μ₂'' with
            | inl ab₂ =>
              simp only [FieldData.irrFields, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_zero] at h1 h2
              have ha := ZMod.val_injective _ h1
              have hb := ZMod.val_injective _ h2
              exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Subtype.ext (Prod.ext ha hb))
            | inr _ => simp [FieldData.irrFields] at h0
      | inr k₁ =>
        cases μ₂ with
        | inl _ => simp [FieldData.irrFields] at h0
        | inr μ₂' =>
          cases μ₂' with
          | inl _ => simp [FieldData.irrFields] at h0
          | inr μ₂'' =>
            cases μ₂'' with
            | inl _ => simp [FieldData.irrFields] at h0
            | inr k₂ =>
              simp only [FieldData.irrFields, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
              exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Subtype.ext (ZMod.val_injective _ h1))

lemma birrFields_lt (D : FieldData) (hq : 2 < D.q) (b : D.BIrr) (i : Fin 3) :
    birrFields D b i < 2 ^ D.labW := by
  have h2 := two_le_labW D
  have hpow := q_sq_le_two_pow_labW D
  have h4 : 4 ≤ 2 ^ D.labW := by nlinarith
  have hq_lt : D.q < 2 ^ D.labW := by nlinarith
  have : NeZero (D.q - 1) := ⟨by omega⟩
  cases b with
  | inl ab =>
    fin_cases i <;> simp [birrFields] <;>
      first | positivity | omega | linarith [h4] | exact (ZMod.val_lt _).trans (by omega)
  | inr γ =>
    fin_cases i <;> simp [birrFields] <;>
      first | positivity | omega | linarith [h4] | exact (ZMod.val_lt _).trans (by omega)

lemma irrFields_lt (D : FieldData) (hq : 2 < D.q) (μ : D.Irr) (i : Fin 3) :
    D.irrFields μ i < 2 ^ D.labW := by
  have h2 := two_le_labW D
  have hpow := q_sq_le_two_pow_labW D
  have h4 : 4 ≤ 2 ^ D.labW := by nlinarith
  have hq_lt : D.q < 2 ^ D.labW := by nlinarith
  have : NeZero (D.q - 1) := ⟨by omega⟩
  have h9 : 9 ≤ D.q ^ 2 := by nlinarith
  have hqsq : D.q ^ 2 - 1 ≠ 0 := by omega
  have : NeZero (D.q ^ 2 - 1) := ⟨hqsq⟩
  cases μ with
  | inl α => fin_cases i <;> simp [FieldData.irrFields] <;> first | positivity | omega | linarith [h4] | exact (ZMod.val_lt _).trans (by omega)
  | inr μ' =>
    cases μ' with
    | inl α => fin_cases i <;> simp [FieldData.irrFields] <;> first | positivity | omega | linarith [h4] | exact (ZMod.val_lt _).trans (by omega)
    | inr μ'' =>
      cases μ'' with
      | inl ab => fin_cases i <;> simp [FieldData.irrFields] <;> first | positivity | omega | linarith [h4] | exact (ZMod.val_lt _).trans (by omega)
      | inr k => fin_cases i <;> simp [FieldData.irrFields] <;> first | positivity | omega | linarith [h4] | exact (ZMod.val_lt k.1).trans (by omega)

lemma outCodeA_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective (outCodeA D) := by
  intro y₁ y₂ h
  have hv := packNat_inj
    (fun j => by
      fin_cases j <;> simp only <;>
        first | exact birrFields_lt D hq _ _ | exact irrFields_lt D hq _ _)
    (fun j => by
      fin_cases j <;> simp only <;>
        first | exact birrFields_lt D hq _ _ | exact irrFields_lt D hq _ _)
    h
  have h1 : y₁.1 = y₂.1 := birrFields_inj D hq (by
    funext i; fin_cases i
    · exact congrFun hv 0
    · exact congrFun hv 1
    · exact congrFun hv 2)
  have h2 : y₁.2.1 = y₂.2.1 := irrFields_inj D hq (by
    funext i; fin_cases i
    · exact congrFun hv 3
    · exact congrFun hv 4
    · exact congrFun hv 5)
  have h3 : y₁.2.2 = y₂.2.2 := birrFields_inj D hq (by
    funext i; fin_cases i
    · exact congrFun hv 6
    · exact congrFun hv 7
    · exact congrFun hv 8)
  rcases y₁ with ⟨a₁, b₁, c₁⟩
  rcases y₂ with ⟨a₂, b₂, c₂⟩
  dsimp only at h1 h2 h3
  rw [h1, h2, h3]

lemma appendCode_inj {X Y : Type} {m n : ℕ} {cx : X → Qubits m} {cy : Y → Qubits n}
    (hcx : Function.Injective cx) (hcy : Function.Injective cy) :
    Function.Injective (appendCode cx cy) := by
  intro p₁ p₂ h
  have h1 : cx p₁.1 = cx p₂.1 := by
    funext i
    have hi := congrFun h ⟨i.val, by omega⟩
    simpa [appendCode, Fin.append, Fin.addCases] using hi
  have h2 : cy p₁.2 = cy p₂.2 := by
    funext j
    have hj := congrFun h ⟨m + j.val, by omega⟩
    simpa [appendCode, Fin.append, Fin.addCases, Nat.add_sub_cancel_left] using hj
  exact Prod.ext (hcx h1) (hcy h2)

lemma poly_fuelVec : Automatic.Poly (fun xs : Str =>
    (true :: true :: xs).flatMap (fun _ =>
      (true :: true :: xs).flatMap (fun _ =>
        (true :: true :: xs).flatMap (fun _ => List.range 2048)))) := by fun_prop

def fuelIdx (xs : List Bool) : List ℕ :=
  List.range ((true :: true :: xs).flatMap (fun _ =>
    (true :: true :: xs).flatMap (fun _ =>
      (true :: true :: xs).flatMap (fun _ => List.range 2048)))).length

def rangeFuel (fuel : List ℕ) (n : ℕ) : List ℕ := fuel.filter (fun i => decide (i < n))

def encNatFuel (fuel : List ℕ) (n : ℕ) : List Bool :=
  ((rangeFuel fuel n).map (fun _ => true)) ++ [false]

@[fun_prop] lemma poly_fuelIdx : Automatic.Poly fuelIdx := by unfold fuelIdx; fun_prop
@[fun_prop] lemma poly_rangeFuel : Automatic.Poly (fun p : List ℕ × ℕ => rangeFuel p.1 p.2) := by
  unfold rangeFuel; fun_prop
@[fun_prop] lemma poly_encNatFuel : Automatic.Poly (fun p : List ℕ × ℕ => encNatFuel p.1 p.2) := by
  unfold encNatFuel; fun_prop

lemma encNatFuel_eq {F n : ℕ} (hn : n ≤ F) :
    encNatFuel (List.range F) n = encNat n := by
  unfold encNatFuel rangeFuel encNat
  rw [filter_range_lt_eq hn]
  have hrep : (List.range n).map (fun _ => true) = List.replicate n true := by
    apply List.ext_getElem <;> simp
  rw [hrep]

lemma fuelIdx_length_eq (xs : List Bool) :
    ((true :: true :: xs).flatMap (fun _ =>
      (true :: true :: xs).flatMap (fun _ =>
        (true :: true :: xs).flatMap (fun _ => List.range 2048)))).length = (xs.length + 2) ^ 3 * 2048 := by
  have h1 : ∀ {α β} (l : List α) (f : α → List β) (k : ℕ),
      (∀ a, (f a).length = k) → (l.flatMap f).length = l.length * k := by
    intro α β l f k hk
    induction l with | nil => simp | cons _ _ ih => simp [hk _, ih]; ring
  rw [h1 _ _ ((xs.length + 2) ^ 2 * 2048)]
  · simp; ring
  · intro _
    rw [h1 _ _ ((xs.length + 2) * 2048)]
    · simp; ring
    · intro _; rw [h1 _ _ 2048 (fun _ => by simp)]; simp

lemma labW_le_two_encData_sq (D : FieldData) : D.labW ≤ 2 * D.encData.length ^ 2 := by
  have hp : D.p < 2 ^ D.p.bits.length := natBits_length_le_iff.mp le_rfl
  have hq : D.q < 2 ^ (D.p.bits.length * D.r) := by
    change D.p ^ D.r < 2 ^ (D.p.bits.length * D.r)
    rw [Nat.pow_mul]; exact Nat.pow_lt_pow_left hp (by have := D.hr; omega)
  have hq2 : D.q ^ 2 < 2 ^ (2 * D.p.bits.length * D.r) := by
    calc D.q ^ 2 = D.q * D.q := sq D.q
      _ < 2 ^ (D.p.bits.length * D.r) * 2 ^ (D.p.bits.length * D.r) := Nat.mul_lt_mul_of_lt_of_lt hq hq
      _ = 2 ^ (2 * D.p.bits.length * D.r) := by rw [← Nat.pow_add]; ring_nf
  have hclog : D.labW ≤ 2 * D.p.bits.length * D.r := by
    unfold FieldData.labW; rw [Nat.clog_le_iff_le_pow (by decide)]; exact le_of_lt hq2
  have hp_len : D.p.bits.length ≤ D.encData.length := by
    obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
    rw [hsuf, List.length_append, List.length_append, encBin_length]; omega
  have hr_len : D.r ≤ D.encData.length := encData_length_ge_r D
  calc D.labW ≤ 2 * D.p.bits.length * D.r := hclog
    _ ≤ 2 * D.encData.length * D.encData.length :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp_len) hr_len
    _ = 2 * D.encData.length ^ 2 := by ring

lemma poly_linW (a b c : ℕ) :
    Automatic.Poly (fun xs : Str => a * labWRaw xs + b * ((rRaw xs + 1) * labWRaw xs) + c) := by
  have hr1 : Automatic.Poly (fun xs : Str => rRaw xs + 1) := by fun_prop
  have hrl : Automatic.Poly (fun xs : Str => (rRaw xs + 1) * labWRaw xs) := by fun_prop
  have ha : Automatic.Poly (fun xs : Str => a * labWRaw xs) := by fun_prop
  have hb : Automatic.Poly (fun xs : Str => b * ((rRaw xs + 1) * labWRaw xs)) := by fun_prop
  have hab : Automatic.Poly (fun xs : Str => a * labWRaw xs + b * ((rRaw xs + 1) * labWRaw xs)) := by fun_prop
  exact by fun_prop

lemma poly_encNat_lin (a b c : ℕ) (ha : a ≤ 20) (hb : b ≤ 20) (hc : c ≤ 20) :
    ∃ fw : Str → Str, PolyTimeComputable fw ∧
      ∀ D : FieldData, fw D.encData = encNat (a * D.labW + b * ((D.r + 1) * D.labW) + c) := by
  rcases poly_fuelIdx with ⟨Pf⟩
  rcases poly_linW a b c with ⟨Pl⟩
  rcases poly_encNatFuel with ⟨Pen⟩
  let P := (Pf.fanout Pl).comp Pen
  refine ⟨_, ⟨((BooleanLists.packProgram.comp P).comp BooleanLists.unpackProgram).stock⟩, fun D => ?_⟩
  have hlab : labWRaw D.encData = D.labW := by simpa using labWRaw_encData_gen D []
  have hr : rRaw D.encData = D.r := by simpa using rRaw_encData_gen D []
  have hr_le : D.r ≤ D.encData.length := encData_length_ge_r D
  have hlab_le : D.labW ≤ 2 * D.encData.length ^ 2 := labW_le_two_encData_sq D
  have hbound : a * D.labW + b * ((D.r + 1) * D.labW) + c ≤ (D.encData.length + 2) ^ 3 * 2048 := by
    have hmul : (D.r + 1) * D.labW ≤ (D.encData.length + 1) * (2 * D.encData.length ^ 2) :=
      Nat.mul_le_mul (by omega) hlab_le
    have ha_le : a * D.labW ≤ 20 * (2 * D.encData.length ^ 2) := Nat.mul_le_mul ha hlab_le
    have hb_le : b * ((D.r + 1) * D.labW) ≤ 20 * ((D.encData.length + 1) * (2 * D.encData.length ^ 2)) :=
      Nat.mul_le_mul hb hmul
    have hpow : 2048 * (D.encData.length + 2) ^ 3 =
        2048 * D.encData.length ^ 3 + 12288 * D.encData.length ^ 2 +
        24576 * D.encData.length + 16384 := by ring
    nlinarith [ha_le, hb_le, hc, hpow]
  dsimp only [Function.comp_def, P]
  change encNatFuel (fuelIdx D.encData) (a * labWRaw D.encData + b * ((rRaw D.encData + 1) * labWRaw D.encData) + c) = _
  rw [hlab, hr]
  unfold fuelIdx
  rw [fuelIdx_length_eq D.encData]
  exact encNatFuel_eq hbound

lemma boolAppCode_id_inj : Function.Injective (boolAppCode (fun x : Qubits 1 => x)) := by
  intro p₁ p₂ h
  have hb : p₁.1 = p₂.1 := by simpa [boolAppCode, Fin.append, Fin.addCases] using congrFun h ⟨0, by decide⟩
  have hq : p₁.2 = p₂.2 := by
    funext i; fin_cases i
    simpa [boolAppCode, Fin.append, Fin.addCases] using congrFun h ⟨1, by decide⟩
  exact Prod.ext hb hq

abbrev MidType (D : FieldData) : Type :=
  (Bool × Qubits 1) × ((D.Lab × Option D.Lab) × OutRegNonHard D)

def midCode (D : FieldData) :
    MidType D → Qubits ((1 + 1) + ((1 * D.labW + (D.r + 1) * D.labW) + 9 * D.labW)) :=
  appendCode (boolAppCode (fun x : Qubits 1 => x))
    (appendCode D.gammaInCode (fun y : OutRegNonHard D => outCodeA D y.1))

lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma norm_Uq_mulVec (D : FieldData) (v : Qubits 1 → ℂ) :
    ∑ i : Qubits 1, ‖((U_q D).mulVec v) i‖ ^ 2 = ∑ j : Qubits 1, ‖v j‖ ^ 2 := by
  rw [sum_qubits1, sum_qubits1]
  set x₀ := v (fun _ => false)
  set x₁ := v (fun _ => true)
  set c : ℝ := Real.sqrt ((D.q : ℝ) / ((D.q : ℝ) + 1))
  set s : ℝ := Real.sqrt (1 / ((D.q : ℝ) + 1))
  have hc2 : c ^ 2 = (D.q : ℝ) / ((D.q : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hs2 : s ^ 2 = 1 / ((D.q : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hq : (0 : ℝ) < (D.q : ℝ) + 1 := by positivity
    rw [hc2, hs2]; field_simp [hq.ne']
  have hv0 : ((U_q D).mulVec v) (fun _ => false) = (c : ℂ) * x₀ - (s : ℂ) * x₁ := by
    simp only [Matrix.mulVec, dotProduct, sum_qubits1, U_q, Matrix.of_apply, c, s, x₀, x₁]
    ring
  have hv1 : ((U_q D).mulVec v) (fun _ => true) = (s : ℂ) * x₀ + (c : ℂ) * x₁ := by
    simp only [Matrix.mulVec, dotProduct, sum_qubits1, U_q, Matrix.of_apply, c, s, x₀, x₁]
  rw [hv0, hv1, complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  nlinarith [hcs]

lemma norm_frame_ctrlUq (D : FieldData)
    (ψ : EuclideanSpace ℂ (MidType D)) :
    ‖WithLp.toLp 2 ((frameMatRight (ctrlMat 1 (U_q D))).mulVec (WithLp.ofLp ψ))‖ ≤ ‖ψ‖ := by
  have sum_split : ∀ v : MidType D → ℂ,
      ∑ z : MidType D, ‖v z‖ ^ 2 =
        ∑ b : (D.Lab × Option D.Lab) × OutRegNonHard D,
          ((∑ q : Qubits 1, ‖v ((false, q), b)‖ ^ 2) + (∑ q : Qubits 1, ‖v ((true, q), b)‖ ^ 2)) := by
    intro v
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  have hsq : ‖WithLp.toLp 2 ((frameMatRight (ctrlMat 1 (U_q D))).mulVec (WithLp.ofLp ψ))‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_split, sum_split]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hfalse : ∀ q : Qubits 1,
        ((frameMatRight (ctrlMat 1 (U_q D))).mulVec (WithLp.ofLp ψ)) ((false, q), b) = ψ ((false, q), b) := by
      intro q
      simp only [Matrix.mulVec, dotProduct, frameMatRight, ctrlMat, Matrix.of_apply]
      rw [Finset.sum_eq_single ((false, q), b)]
      · simp
      · intro z _ hz
        by_cases hzb : z.2 = b
        · by_cases hz1 : z.1.1 = false
          · have hzq : z.1.2 ≠ q := fun h => hz (Prod.ext (Prod.ext hz1 h) hzb)
            simp [hzb, hz1, Matrix.one_apply_ne hzq.symm]
          · simp [hzb, hz1]
        · simp [Ne.symm hzb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have htrue : ∀ q : Qubits 1,
        ((frameMatRight (ctrlMat 1 (U_q D))).mulVec (WithLp.ofLp ψ)) ((true, q), b) =
          ((U_q D).mulVec (fun r => ψ ((true, r), b))) q := by
      intro q
      simp only [Matrix.mulVec, dotProduct, frameMatRight, ctrlMat, Matrix.of_apply]
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single b]
      · rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp
      · intro b' _ hb'
        rw [Finset.sum_eq_zero]; intro a _; simp [hb'.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp only [hfalse, htrue]
    rw [norm_Uq_mulVec D (fun r => ψ ((true, r), b))]
  nlinarith [norm_nonneg (WithLp.toLp 2 ((frameMatRight (ctrlMat 1 (U_q D))).mulVec (WithLp.ofLp ψ))),
    norm_nonneg ψ]

lemma stage_uq_framed :
    UniformlyImplementsOn (fun D => 2 < D.q) midCode midCode
      (fun D => frameMatRight (ctrlMat 1 (U_q D))) := by
  have hUq : UniformlyImplementsOn (fun _ => True)
      (fun _ (x : Qubits 1) => x) (fun _ (y : Qubits 1) => y) U_q :=
    sk_uniform_u2 U_q (fun D _ => U_q_unitary D) U_q_approx
  have hCtrl0 := uniformlyImplementsOn_controlled hUq
  have hCtrl := uniformlyImplementsOn_mono (P' := fun D => 2 < D.q) hCtrl0 (fun _ _ => trivial)
  have hgm_out_inj : ∀ D : FieldData, 2 < D.q →
      Function.Injective (appendCode D.gammaInCode (fun y : OutRegNonHard D => outCodeA D y.1)) :=
    fun D hq => appendCode_inj (gammaInCode_inj D hq) ((outCodeA_inj D hq).comp Subtype.val_injective)
  have hw2 : ∃ fw, PolyTimeComputable fw ∧ ∀ D : FieldData, 2 < D.q → fw D.encData = encNat (1 + 1) := by
    obtain ⟨fw, hpc, heq⟩ := poly_encNat_lin 0 0 2 (by decide) (by decide) (by decide)
    exact ⟨fw, hpc, fun D _ => by simpa using heq D⟩
  have hw_gm_out : ∃ fb, PolyTimeComputable fb ∧
      ∀ D : FieldData, 2 < D.q → fb D.encData = encNat ((1 * D.labW + (D.r + 1) * D.labW) + 9 * D.labW) := by
    obtain ⟨fb, hpc, heq⟩ := poly_encNat_lin 10 1 0 (by decide) (by decide) (by decide)
    refine ⟨fb, hpc, fun D _ => ?_⟩
    rw [heq D, show 10 * D.labW + 1 * ((D.r + 1) * D.labW) + 0 =
      (1 * D.labW + (D.r + 1) * D.labW) + 9 * D.labW by ring]
  apply uniformlyImplementsOn_frame_right
  · convert hCtrl
  · exact hgm_out_inj
  · exact hw2
  · exact hw_gm_out

lemma stage_dgate_framed :
    UniformlyImplementsOn (fun D => 2 < D.q) midCode midCode
      (fun D => frameMat (frameMatRight (subMat (Dgate D)))) := by
  have hw2 : ∃ fw, PolyTimeComputable fw ∧ ∀ D : FieldData, 2 < D.q → fw D.encData = encNat (1 + 1) := by
    obtain ⟨fw, hpc, heq⟩ := poly_encNat_lin 0 0 2 (by decide) (by decide) (by decide)
    exact ⟨fw, hpc, fun D _ => by simpa using heq D⟩
  have hw_gm : ∃ fw, PolyTimeComputable fw ∧
      ∀ D : FieldData, 2 < D.q → fw D.encData = encNat (1 * D.labW + (D.r + 1) * D.labW) := by
    obtain ⟨fw, hpc, heq⟩ := poly_encNat_lin 1 1 0 (by decide) (by decide) (by decide)
    refine ⟨fw, hpc, fun D _ => ?_⟩
    rw [heq D, show 1 * D.labW + 1 * ((D.r + 1) * D.labW) + 0 = 1 * D.labW + (D.r + 1) * D.labW by ring]
  have hw_out : ∃ fb, PolyTimeComputable fb ∧
      ∀ D : FieldData, 2 < D.q → fb D.encData = encNat (9 * D.labW) := by
    obtain ⟨fb, hpc, heq⟩ := poly_encNat_lin 9 0 0 (by decide) (by decide) (by decide)
    refine ⟨fb, hpc, fun D _ => ?_⟩
    rw [heq D, show 9 * D.labW + 0 * ((D.r + 1) * D.labW) + 0 = 9 * D.labW by ring]
  have hDg_r : UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => appendCode D.gammaInCode (fun y : OutRegNonHard D => outCodeA D y.1))
      (fun D => appendCode D.gammaInCode (fun y : OutRegNonHard D => outCodeA D y.1))
      (fun D => frameMatRight (subMat (Dgate D))) :=
    uniformlyImplementsOn_frame_right (fun D (y : OutRegNonHard D) => outCodeA D y.1)
      stage_Dgate_uniform (fun D hq => (outCodeA_inj D hq).comp Subtype.val_injective) hw_gm hw_out
  exact uniformlyImplementsOn_frame (fun _ : FieldData => boolAppCode (fun x : Qubits 1 => x))
    hDg_r (fun _ _ => boolAppCode_id_inj) hw2


lemma stage23_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q) midCode midCode
      (fun D => frameMat (frameMatRight (subMat (Dgate D))) * frameMatRight (ctrlMat 1 (U_q D))) :=
  @uniformlyImplementsOn_seq (fun D => 2 < D.q) MidType MidType MidType _ _ _ _ _ _
    midCode midCode midCode
    (fun D => frameMatRight (ctrlMat 1 (U_q D)))
    (fun D => frameMat (frameMatRight (subMat (Dgate D))))
    stage_uq_framed stage_dgate_framed (fun D _ ψ => norm_frame_ctrlUq D ψ)

end GL2QFT_TotalANonHardStage23_Aux

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity GL2QFT_TotalANonHardStage23_Aux in
theorem solution :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => appendCode (boolAppCode (fun x : Qubits 1 => x))
        (appendCode D.gammaInCode (fun y : OutRegNonHard D => outCodeA D y.1)))
      (fun D => appendCode (boolAppCode (fun x : Qubits 1 => x))
        (appendCode D.gammaInCode (fun y : OutRegNonHard D => outCodeA D y.1)))
      (fun D =>
        let c : ℂ := (Real.sqrt ((D.q : ℝ) / ((D.q : ℝ) + 1)) : ℂ)
        let s : ℂ := (Real.sqrt (1 / ((D.q : ℝ) + 1)) : ℂ)
        let Uq : Matrix (Qubits 1) (Qubits 1) ℂ := Matrix.of fun i j =>
          match i 0, j 0 with
          | false, false => c | false, true => -s | true, false => s | true, true => c
        frameMat (frameMatRight (subMat (Dgate D))) * frameMatRight (ctrlMat 1 Uq)) :=
  stage23_uniform
