-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.eq_32_solver_machine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:21:15.234343+00:00
-- url     : https://prove2.me/submissions/cfe6ea2d-e6e2-437c-a1ef-d55716ec9193

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline
import Definitions.hex_c2.hex_e7.Def_STOC2027BoolCSP_Approximation_SDPSolver
import Definitions.hex_09.hex_ea.Def_STOC2027BoolCSP_Approximation_ScoreFactor
import Definitions.hex_82.hex_92.Def_STOC2027BoolCSP_Approximation_Sampler
import Definitions.hex_e2.hex_4f.Def_STOC2027BoolCSP_Approximation_RawDataU
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine
import Theorems.hex_6f.hex_c9.Thm_STOC2027BoolCSP_Approximation_Raw_sdp_polytime
import Theorems.hex_f9.hex_7f.Thm_STOC2027BoolCSP_Approximation_det_machine_of_polytime

-- ===== Solutions/Sol_e32_Codec.lean =====
section

/-!
# Parsing request codes in polynomial time

Reusable codecs for the self-delimiting codes of `Def_STOC2027BoolCSP_Approximation_Encoding`
(namespace `STOC2027BoolCSP.Approximation.Codec`):
* `leadTrue` (unary codes), `readNat` (natCode), `readTok` (natCode streams), `readRat` (ratCode),
  `readCons` (constraintCode), with polynomial-time certificates `*_pt` and inversion lemmas
  `leadTrue_unaryCode`, `readNat_natCode`, `iterate_readTok`, `readRat_ratCode`,
  `readCons_constraintCode`, `iterate_readCons`;
* the request parser `parseReq`, `parseReq_pt`, `parseReq_requestCode`;
* writers `unaryCode_pt`, `natCode_pt`, `intCode_pt`, `ratCode_pt` (tidy layer), `ratCode_polytime`.
-/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

namespace STOC2027BoolCSP.Approximation.Codec

def leadTrue (u : List Bool) : ℕ := (u.takeWhile id).length

def ltStep (s : Bool × ℕ) (b : Bool) : Bool × ℕ := if s.1 && b then (true, s.2 + 1) else (false, s.2)

lemma foldl_ltStep_false (u : List Bool) (c : ℕ) : u.foldl ltStep (false, c) = (false, c) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [ltStep, ih]

lemma foldl_ltStep (u : List Bool) (c : ℕ) : u.foldl ltStep (true, c) = ((u.all id), c + leadTrue u) := by
  induction u generalizing c with
  | nil => simp [leadTrue]
  | cons b u ih =>
    cases b
    · simp [ltStep, foldl_ltStep_false, leadTrue]
    · simp only [List.foldl_cons, ltStep, Bool.and_self, if_true, ih, leadTrue, List.takeWhile_cons,
        id_eq, List.length_cons, List.all_cons, Bool.true_and]
      simp; omega

lemma leadTrue_eq (u : List Bool) : leadTrue u = (u.foldl ltStep (true, 0)).2 := by
  rw [foldl_ltStep]; simp

theorem leadTrue_pt : ComputableTidilyInPolyTime leadTrue encBits encUnary := by
  have hstep : ComputableTidilyInPolyTime (fun p : (Bool × ℕ) × Bool => ltStep p.1 p.2)
      (encPair (encPair encBool encUnary) encBool) (encPair encBool encUnary) := by
    unfold ltStep; fun_prop
  have h := foldl_of_bounded_growth (encA := encBool) (encL := encBits) (list := fun u : List Bool => u)
    (init := fun _ => ((true, 0) : Bool × ℕ)) id' (const _) hstep (growth := 1) (by
      intro s b
      unfold ltStep
      split_ifs <;> simp [encUnary_apply])
  have h2 := (snd encBool encUnary).comp h
  simpa [Function.comp_def, ← leadTrue_eq] using h2

@[fun_prop]
theorem leadTrue_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool}
    (hf : ComputableTidilyInPolyTime f encIn encBits) :
    ComputableTidilyInPolyTime (fun a => leadTrue (f a)) encIn encUnary := leadTrue_pt.comp hf

@[fun_prop]
theorem bitsDrop' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool} {c : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encBits) (hc : ComputableTidilyInPolyTime c encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => (f a).drop (c a)) encIn encBits :=
  (dropUnary (encA := encBool) (encL := encBits)).comp (hf.prod hc)

@[fun_prop]
theorem bitsTake' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool} {c : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encBits) (hc : ComputableTidilyInPolyTime c encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => (f a).take (c a)) encIn encBits :=
  listToBits.comp (listTakeWithInput (bitsToList.comp hf) hc)

@[fun_prop]
theorem ofBits' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool}
    (hf : ComputableTidilyInPolyTime f encIn encBits) :
    ComputableTidilyInPolyTime (fun a => ofBits (f a)) encIn encNat := bitsToNat.comp hf

/-- Read one `natCode` from the front of a word: its value and the remaining word. -/
def readNat (w : List Bool) : ℕ × List Bool :=
  (ofBits ((w.drop (leadTrue w + 1)).take (leadTrue w)), w.drop (2 * leadTrue w + 1))

theorem readNat_pt : ComputableTidilyInPolyTime readNat encBits (encPair encNat encBits) := by
  unfold readNat
  fun_prop


lemma ofBits_bits' (a : ℕ) : ofBits a.bits = a := Nat.foldr_bit_bits a

lemma natCode_eq (a : ℕ) : natCode a = List.replicate a.bits.length true ++ false :: a.bits := by
  simp [natCode, unaryCode]

lemma leadTrue_replicate (k : ℕ) (rest : List Bool) :
    leadTrue (List.replicate k true ++ false :: rest) = k := by
  unfold leadTrue
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ]

lemma leadTrue_unaryCode (k : ℕ) (rest : List Bool) : leadTrue (unaryCode k ++ rest) = k := by
  simpa [unaryCode] using leadTrue_replicate k rest

lemma leadTrue_natCode (a : ℕ) (rest : List Bool) : leadTrue (natCode a ++ rest) = a.bits.length := by
  rw [natCode_eq]; simpa using leadTrue_replicate a.bits.length (a.bits ++ rest)

theorem readNat_natCode (a : ℕ) (rest : List Bool) : readNat (natCode a ++ rest) = (a, rest) := by
  unfold readNat
  simp only [leadTrue_natCode]
  rw [natCode_eq]
  have h1 : (List.replicate a.bits.length true ++ false :: a.bits ++ rest).drop
      (2 * a.bits.length + 1) = rest := by
    apply List.drop_left'
    simp; omega
  have h2 : ((List.replicate a.bits.length true ++ false :: a.bits ++ rest).drop
      (a.bits.length + 1)).take a.bits.length = a.bits := by
    rw [show List.replicate a.bits.length true ++ false :: a.bits ++ rest =
      (List.replicate a.bits.length true ++ [false]) ++ (a.bits ++ rest) by simp]
    rw [List.drop_left' (by simp)]
    simp
  rw [h1, h2, ofBits_bits']

lemma natCode_length (a : ℕ) : (natCode a).length = 2 * a.bits.length + 1 := by
  simp [natCode, unaryCode]; omega

/-- Read one natCode and append it to an accumulator. -/
def readTok (s : List Bool × List ℕ) : List Bool × List ℕ :=
  ((readNat s.1).2, s.2 ++ [(readNat s.1).1])

theorem readTok_pt : ComputableTidilyInPolyTime readTok (encPair encBits (encList encNat))
    (encPair encBits (encList encNat)) := by
  unfold readTok
  fun_prop

lemma iterate_readTok (l : List ℕ) (rest : List Bool) (acc : List ℕ) :
    readTok^[l.length] (l.flatMap natCode ++ rest, acc) = (rest, acc ++ l) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc]
    simp only [readTok, readNat_natCode]
    rw [ih]; simp

lemma bits_ofBits_length_le (w : List Bool) : (ofBits w).bits.length ≤ w.length := by
  rw [bits_ofBits]
  exact (List.rdropWhile_prefix (p := fun b => !b) (l := w)).length_le

/-- Size facts for `readNat`: the value has at most `leadTrue` bits and the rest is the suffix after
`2 * leadTrue + 1` bits. -/
lemma readNat_fst_bits_le (w : List Bool) :
    (readNat w).1.bits.length ≤ min (leadTrue w) (w.length - (leadTrue w + 1)) := by
  unfold readNat
  have := bits_ofBits_length_le ((w.drop (leadTrue w + 1)).take (leadTrue w))
  simp only [List.length_take, List.length_drop] at this
  omega

lemma readNat_snd (w : List Bool) : (readNat w).2 = w.drop (2 * leadTrue w + 1) := rfl

lemma readNat_suffix (w : List Bool) : (readNat w).2 <:+ w := List.drop_suffix _ _

lemma readNat_size (w : List Bool) :
    2 * (readNat w).1.bits.length + 1 + (readNat w).2.length ≤ w.length + 1 := by
  have h := readNat_fst_bits_le w
  rw [readNat_snd, List.length_drop]
  omega

/-- Potential of a token-reading state: it never increases. -/
lemma readTok_pot (s : List Bool × List ℕ) :
    (encList encNat (readTok s).2).length + 2 * (readTok s).1.length ≤
      (encList encNat s.2).length + 2 * s.1.length + 2 := by
  have h := readNat_size s.1
  simp only [readTok, length_encList, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, encNat_apply]
  omega


/-- The rational with sign bit `s`, absolute numerator `a` and denominator `d`. -/
def ratOf (s : Bool) (a d : ℕ) : ℚ := (if s then -(a : ℚ) else (a : ℚ)) / (d : ℚ)

theorem ratOf_pt : ComputableTidilyInPolyTime (fun p : Bool × ℕ × ℕ => ratOf p.1 p.2.1 p.2.2)
    (encPair encBool (encPair encNat encNat)) Encoding.encRat := by
  unfold ratOf
  apply ComputableInPolyTime.tidy
  fun_prop

/-- Read one `ratCode` (sign bit, natCode of `|num|`, natCode of `den`). -/
def readRat (w : List Bool) : ℚ × List Bool :=
  (ratOf ((w.take 1).any id) (readNat (w.drop 1)).1 (readNat (readNat (w.drop 1)).2).1,
    (readNat (readNat (w.drop 1)).2).2)

theorem readRat_pt : ComputableTidilyInPolyTime readRat encBits (encPair Encoding.encRat encBits) := by
  unfold readRat
  have h1 : ComputableTidilyInPolyTime (fun w : List Bool => (w.take 1).any id) encBits encBool := by
    fun_prop
  have h2 : ComputableTidilyInPolyTime (fun w : List Bool => readNat (w.drop 1)) encBits
      (encPair encNat encBits) := readNat_pt.comp (by fun_prop)
  have h3 : ComputableTidilyInPolyTime (fun w : List Bool => readNat (readNat (w.drop 1)).2) encBits
      (encPair encNat encBits) := readNat_pt.comp ((snd _ _).comp h2)
  have hq := ratOf_pt.comp (h1.prod (((fst _ _).comp h2).prod ((fst _ _).comp h3)))
  exact hq.prod ((snd _ _).comp h3)

theorem readRat_ratCode (q : ℚ) (rest : List Bool) : readRat (ratCode q ++ rest) = (q, rest) := by
  unfold readRat
  simp only [ratCode, intCode, List.cons_append, List.append_assoc, List.take_succ_cons, List.take_zero,
    List.any_cons, List.any_nil, id_eq, Bool.or_false, List.drop_succ_cons, List.drop_zero,
    readNat_natCode]
  refine Prod.ext ?_ rfl
  unfold ratOf
  conv_rhs => rw [← Rat.num_div_den q]
  congr 1
  by_cases h : q.num < 0
  · simp [h]
    rw [abs_of_neg (by exact_mod_cast h), neg_neg]
  · simp [h]
    exact Rat.num_nonneg.mp (by omega)


@[fun_prop]
theorem minUB' {γ : Type} {encIn : γ ↪ List Bool} {c v : γ → ℕ}
    (hc : ComputableTidilyInPolyTime c encIn encUnary) (hv : ComputableTidilyInPolyTime v encIn encNat) :
    ComputableTidilyInPolyTime (fun a => min (c a) (v a)) encIn encUnary :=
  (ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.of_tidy hc)
    (ComputableInPolyTime.of_tidy hv)).tidy

/-- Read `count` natCodes from the front of a word, accumulating their values. -/
theorem iterate_readTok_pt {γ : Type} {encIn : γ ↪ List Bool} {count : γ → ℕ}
    {init : γ → List Bool × List ℕ}
    (hc : ComputableTidilyInPolyTime count encIn encUnary)
    (hi : ComputableTidilyInPolyTime init encIn (encPair encBits (encList encNat))) :
    ComputableTidilyInPolyTime (fun a => readTok^[count a] (init a)) encIn
      (encPair encBits (encList encNat)) :=
  iterate_of_bounded_growth hc hi readTok_pt (growth := 2) (by
    intro s
    have := readTok_pot s
    simp only [length_encPair, encBits_apply]
    omega)

lemma iterate_readTok_pot (k : ℕ) (s : List Bool × List ℕ) :
    (encList encNat (readTok^[k] s).2).length + 2 * (readTok^[k] s).1.length ≤
      (encList encNat s.2).length + 2 * s.1.length + 2 * k := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have := ih (readTok s)
    have := readTok_pot s
    omega

lemma iterate_readTok_suffix (k : ℕ) (s : List Bool × List ℕ) : (readTok^[k] s).1 <:+ s.1 := by
  induction k generalizing s with
  | zero => exact List.suffix_refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (readTok s)).trans (readNat_suffix s.1)

/-- Raw constraint: (scope, truth table bits), weight. -/
abbrev RawCons := (List ℕ × List Bool) × ℚ

abbrev encRawCons : RawCons ↪ List Bool :=
  encPair (encPair (encList encNat) encBits) Encoding.encRat

/-- The scope read for a constraint whose arity code starts the word. -/
def scopeRead (w : List Bool) : List Bool × List ℕ :=
  readTok^[min (readNat w).2.length (readNat w).1] ((readNat w).2, [])

theorem scopeRead_pt : ComputableTidilyInPolyTime scopeRead encBits (encPair encBits (encList encNat)) := by
  unfold scopeRead
  apply iterate_readTok_pt
  · fun_prop
  · have := readNat_pt
    fun_prop

/-- Number of truth-table bits to read. -/
def ttLen (w : List Bool) : ℕ :=
  min (scopeRead w).1.length (2 ^ min (scopeRead w).1.length (readNat w).1)

/-- Read one constraint code. -/
def readCons (s : List Bool × List RawCons) : List Bool × List RawCons :=
  ((readRat ((scopeRead s.1).1.drop (ttLen s.1))).2,
    s.2 ++ [(((scopeRead s.1).2, (scopeRead s.1).1.take (ttLen s.1)),
      (readRat ((scopeRead s.1).1.drop (ttLen s.1))).1)])

theorem readCons_pt : ComputableTidilyInPolyTime readCons (encPair encBits (encList encRawCons))
    (encPair encBits (encList encRawCons)) := by
  have hw : ComputableTidilyInPolyTime (fun s : List Bool × List RawCons => s.1)
    (encPair encBits (encList encRawCons)) encBits := fst _ _
  have hsr := scopeRead_pt.comp hw
  have hrn := readNat_pt.comp hw
  have htl : ComputableTidilyInPolyTime (fun s : List Bool × List RawCons => ttLen s.1)
      (encPair encBits (encList encRawCons)) encUnary := by
    unfold ttLen
    have hl : ComputableTidilyInPolyTime (fun s : List Bool × List RawCons => (scopeRead s.1).1.length)
      (encPair encBits (encList encRawCons)) encUnary := length_bits.comp ((fst _ _).comp hsr)
    exact minUB' hl (binary_two_pow.comp (minUB' hl ((fst _ _).comp hrn)))
  have hr2 : ComputableTidilyInPolyTime (fun s : List Bool × List RawCons => (scopeRead s.1).1)
    (encPair encBits (encList encRawCons)) encBits := (fst _ _).comp hsr
  have hrr := readRat_pt.comp (bitsDrop' hr2 htl)
  unfold readCons
  have hrr1 : ComputableTidilyInPolyTime
      (fun s : List Bool × List RawCons => (readRat ((scopeRead s.1).1.drop (ttLen s.1))).1)
      (encPair encBits (encList encRawCons)) Encoding.encRat := (fst _ _).comp hrr
  have hrr2 : ComputableTidilyInPolyTime
      (fun s : List Bool × List RawCons => (readRat ((scopeRead s.1).1.drop (ttLen s.1))).2)
      (encPair encBits (encList encRawCons)) encBits := (snd _ _).comp hrr
  have hsc : ComputableTidilyInPolyTime (fun s : List Bool × List RawCons => (scopeRead s.1).2)
    (encPair encBits (encList encRawCons)) (encList encNat) := (snd _ _).comp hsr
  have htt : ComputableTidilyInPolyTime
      (fun s : List Bool × List RawCons => (scopeRead s.1).1.take (ttLen s.1))
      (encPair encBits (encList encRawCons)) encBits := bitsTake' hr2 htl
  have hel := (hsc.prod htt).prod hrr1
  exact hrr2.prod (listAppend' (snd _ _) (cons' hel (const [])))


theorem encRat_length (q : ℚ) :
    (Encoding.encRat q).length = 2 * (q.num.natAbs.bits.length + 1) + 1 + q.den.bits.length := by
  have : Encoding.encRat q = Encoding.frame (decide (q.num < 0) :: q.num.natAbs.bits) ++ q.den.bits := rfl
  rw [this]
  simp [Encoding.frame]
  ring

theorem intDivNat_bounds (z : ℤ) (d : ℕ) :
    ((z : ℚ) / (d : ℚ)).num.natAbs ≤ z.natAbs ∧ ((z : ℚ) / (d : ℚ)).den ≤ max d 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : (z : ℚ) / (d : ℚ) = Rat.divInt z d := by rw [Rat.divInt_eq_div]; simp
  rw [e]
  constructor
  · rcases eq_or_ne z 0 with rfl | hz
    · simp
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd z hd'))
  · have := Rat.den_dvd z d
    have h2 : (Rat.divInt z d).den ∣ d := by exact_mod_cast this
    exact (Nat.le_of_dvd hd h2).trans (le_max_left _ _)

lemma bits_length_mono {a b : ℕ} (h : a ≤ b) : a.bits.length ≤ b.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]; exact Nat.size_le_size h

theorem ratOf_bounds (s : Bool) (a d : ℕ) :
    (ratOf s a d).num.natAbs ≤ a ∧ (ratOf s a d).den ≤ max d 1 := by
  have e : ratOf s a d = (((if s then -(a : ℤ) else (a : ℤ)) : ℤ) : ℚ) / (d : ℚ) := by
    unfold ratOf; split <;> simp
  rw [e]
  have := intDivNat_bounds (if s then -(a : ℤ) else (a : ℤ)) d
  cases s <;> simpa using this

lemma readRat_suffix (w : List Bool) : (readRat w).2 <:+ w :=
  ((readNat_suffix _).trans (readNat_suffix _)).trans (List.drop_suffix _ _)

theorem readRat_size (w : List Bool) : (Encoding.encRat (readRat w).1).length ≤ 3 * w.length + 4 := by
  rw [encRat_length]
  obtain ⟨h1, h2⟩ := ratOf_bounds ((w.take 1).any id) (readNat (w.drop 1)).1
    (readNat (readNat (w.drop 1)).2).1
  have hb1 := bits_length_mono h1
  have hb2 := bits_length_mono h2
  have ha := readNat_fst_bits_le (w.drop 1)
  have hd := readNat_fst_bits_le (readNat (w.drop 1)).2
  have hs := (readNat_suffix (w.drop 1)).length_le
  have hmax : (max (readNat (readNat (w.drop 1)).2).1 1).bits.length ≤
      (readNat (readNat (w.drop 1)).2).1.bits.length + 1 := by
    rcases le_total (readNat (readNat (w.drop 1)).2).1 1 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h]; omega
  simp only [readRat, List.length_drop] at *
  omega

lemma scopeRead_suffix (w : List Bool) : (scopeRead w).1 <:+ w :=
  (iterate_readTok_suffix _ _).trans (readNat_suffix w)

lemma scopeRead_size (w : List Bool) : (encList encNat (scopeRead w).2).length ≤ 4 * w.length := by
  have := iterate_readTok_pot (min (readNat w).2.length (readNat w).1) ((readNat w).2, [])
  have hs := (readNat_suffix w).length_le
  have hm : min (readNat w).2.length (readNat w).1 ≤ (readNat w).2.length := Nat.min_le_left _ _
  simp only [scopeRead] at *
  simp only [encList_nil, List.length_nil] at this
  omega

lemma readCons_suffix (s : List Bool × List RawCons) : (readCons s).1 <:+ s.1 :=
  ((readRat_suffix _).trans (List.drop_suffix _ _)).trans (scopeRead_suffix _)

/-- The element appended by `readCons`. -/
lemma readCons_snd (s : List Bool × List RawCons) : ∃ e, (readCons s).2 = s.2 ++ [e] ∧
    (encRawCons e).length ≤ 25 * s.1.length + 10 := by
  refine ⟨_, rfl, ?_⟩
  have h1 := scopeRead_size s.1
  have h2 := (scopeRead_suffix s.1).length_le
  have h3 := readRat_size ((scopeRead s.1).1.drop (ttLen s.1))
  simp only [List.length_drop] at h3 ⊢
  simp only [encRawCons, length_encPair, encBits_apply, List.length_take]
  have : min (ttLen s.1) (scopeRead s.1).1.length ≤ (scopeRead s.1).1.length := Nat.min_le_right _ _
  omega


lemma length_le_flatMap_natCode (l : List ℕ) : l.length ≤ (l.flatMap natCode).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, natCode_length]; omega

/-- The raw form of one constraint, as in `rawInst`. -/
def consRaw {n : ℕ} (c : Constraint n) : RawCons :=
  ((List.ofFn fun j => (c.scope j).val, truthTableCode c.arity c.pred), c.weight)

lemma truthTableCode_length (r : ℕ) (P : (Fin r → Bool) → Bool) :
    (truthTableCode r P).length = 2 ^ r := by simp [truthTableCode]

theorem readCons_constraintCode {n : ℕ} (c : Constraint n) (rest : List Bool) (acc : List RawCons) :
    readCons (constraintCode c ++ rest, acc) = (rest, acc ++ [consRaw c]) := by
  set l : List ℕ := List.ofFn fun j => (c.scope j).val with hl
  have hflat : (List.ofFn c.scope).flatMap (fun v => natCode v.val) = l.flatMap natCode := by
    rw [hl, show (List.ofFn fun j => ((c.scope j) : ℕ)) = (List.ofFn c.scope).map Fin.val from
      List.map_ofFn.symm, List.flatMap_map]
  have hlen : l.length = c.arity := by simp [hl]
  set tt := truthTableCode c.arity c.pred with htt
  have htl : tt.length = 2 ^ c.arity := truthTableCode_length _ _
  have hcode : constraintCode c ++ rest =
      natCode c.arity ++ (l.flatMap natCode ++ (tt ++ (ratCode c.weight ++ rest))) := by
    simp [constraintCode, hflat, htt]
  have hsr : scopeRead (constraintCode c ++ rest) = (tt ++ (ratCode c.weight ++ rest), l) := by
    unfold scopeRead
    rw [hcode, readNat_natCode]
    have h1 := length_le_flatMap_natCode l
    have hm : min (l.flatMap natCode ++ (tt ++ (ratCode c.weight ++ rest))).length c.arity = l.length := by
      simp only [List.length_append]; omega
    simp only
    rw [hm]
    have := iterate_readTok l (tt ++ (ratCode c.weight ++ rest)) []
    simpa using this
  have hpow : c.arity ≤ 2 ^ c.arity := (Nat.lt_two_pow_self).le
  have hT : ttLen (constraintCode c ++ rest) = 2 ^ c.arity := by
    unfold ttLen
    rw [hsr]
    have hra : (readNat (constraintCode c ++ rest)).1 = c.arity := by rw [hcode, readNat_natCode]
    rw [hra]
    have hL : 2 ^ c.arity ≤ (tt ++ (ratCode c.weight ++ rest)).length := by
      simp only [List.length_append]; omega
    have h1 : min (tt ++ (ratCode c.weight ++ rest)).length c.arity = c.arity := Nat.min_eq_right (by omega)
    rw [h1, Nat.min_eq_right hL]
  unfold readCons
  simp only [hsr, hT]
  rw [← htl, List.drop_left, List.take_left, readRat_ratCode]
  rfl

theorem iterate_readCons {n : ℕ} (l : List (Constraint n)) (rest : List Bool) (acc : List RawCons) :
    readCons^[l.length] (l.flatMap constraintCode ++ rest, acc) = (rest, acc ++ l.map consRaw) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc,
      readCons_constraintCode, ih]
    simp


/-! ### The request parser -/

/-- The word after the unary variable count. -/
def afterN (w : List Bool) : List Bool := w.drop (leadTrue w + 1)

/-- Read the constraint list: its length code, then that many constraint codes (at most `|w|`). -/
def consRead (w : List Bool) : List Bool × List RawCons :=
  readCons^[min w.length (readNat (afterN w)).1] ((readNat (afterN w)).2, [])

/-- The parser of request codes. -/
def parseReq (w : List Bool) : Raw.RawInst × ℚ :=
  ((leadTrue w, (consRead w).2), (readRat (consRead w).1).1)

theorem consRead_pt : ComputableTidilyInPolyTime consRead encBits (encPair encBits (encList encRawCons)) := by
  have hc : ComputableTidilyInPolyTime (fun w : List Bool => min w.length (readNat (afterN w)).1)
      encBits encUnary := by
    unfold afterN
    have := readNat_pt
    fun_prop
  have hi : ComputableTidilyInPolyTime (fun w : List Bool =>
      (((readNat (afterN w)).2, []) : List Bool × List RawCons)) encBits
      (encPair encBits (encList encRawCons)) := by
    unfold afterN
    have := readNat_pt
    fun_prop
  refine (iterate_spec hc hi readCons_pt
    (fun w i st => st.1 <:+ w ∧ st.2.length ≤ i ∧
      ∀ e ∈ st.2, (encRawCons e).length ≤ 25 * w.length + 10)
    (fun w => ⟨(readNat_suffix _).trans (List.drop_suffix _ _), by simp, by simp⟩) ?_
    (size := fun w => 2 * w.length + 1 + w.length * (50 * w.length + 21))
    (PolyBounded.of_forall_le 100 2 (fun w => by
      simp only [encBits_apply]
      nlinarith)) ?_).1
  · intro w i st _ ⟨hsuf, hlen, hall⟩
    obtain ⟨e, he, hbd⟩ := readCons_snd st
    refine ⟨(readCons_suffix st).trans hsuf, ?_, ?_⟩
    · rw [he]; simp; omega
    · intro x hx
      rw [he, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hall x hx
      · have := hsuf.length_le; omega
  · intro w i st hi ⟨hsuf, hlen, hall⟩
    have hsum : (encList encRawCons st.2).length ≤ st.2.length * (50 * w.length + 21) := by
      rw [length_encList]
      have : ∀ x ∈ st.2.map (fun a => 2 * (encRawCons a).length + 1), x ≤ 50 * w.length + 21 := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        have := hall e he; omega
      simpa using List.sum_le_card_nsmul _ _ this
    have hi' : st.2.length ≤ w.length := by
      have : min w.length (readNat (afterN w)).1 ≤ w.length := Nat.min_le_left _ _
      omega
    have := Nat.mul_le_mul_right (50 * w.length + 21) hi'
    have := hsuf.length_le
    simp only [length_encPair, encBits_apply]
    omega

theorem parseReq_pt : ComputableTidilyInPolyTime parseReq encBits
    (encPair Raw.encRawInst Encoding.encRat) := by
  unfold parseReq
  have h := consRead_pt
  have hr := readRat_pt.comp ((fst _ _).comp h)
  have h1 : ComputableTidilyInPolyTime (fun w : List Bool => leadTrue w) encBits encUnary :=
    leadTrue_pt
  exact (h1.prod ((snd _ _).comp h)).prod ((fst _ _).comp hr)

theorem parseReq_requestCode (I : Instance) (ε : ℚ) : parseReq (requestCode I ε) = (Raw.rawInst I, ε) := by
  have hw : requestCode I ε = unaryCode I.n ++
      (natCode I.cons.length ++ (I.cons.flatMap constraintCode ++ ratCode ε)) := by
    simp [requestCode, instanceCode, listCode]
  have hlt : leadTrue (requestCode I ε) = I.n := by rw [hw, leadTrue_unaryCode]
  have haf : afterN (requestCode I ε) = natCode I.cons.length ++ (I.cons.flatMap constraintCode ++ ratCode ε) := by
    unfold afterN
    rw [hlt, hw]
    exact List.drop_left' (by simp [unaryCode])
  have hcount : min (requestCode I ε).length (readNat (afterN (requestCode I ε))).1 = I.cons.length := by
    rw [haf, readNat_natCode]
    apply Nat.min_eq_right
    have : I.cons.length ≤ (I.cons.flatMap constraintCode).length := by
      clear hw hlt haf
      induction I.cons with
      | nil => simp
      | cons c l ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have : 1 ≤ (constraintCode c).length := by
          simp only [constraintCode, List.length_append, natCode_length]; omega
        omega
    rw [hw]; simp only [List.length_append]; omega
  have hcr : consRead (requestCode I ε) = (ratCode ε, I.cons.map consRaw) := by
    unfold consRead
    rw [hcount, haf, readNat_natCode]
    have := iterate_readCons I.cons (ratCode ε) []
    simpa using this
  unfold parseReq
  rw [hcr, hlt]
  have := readRat_ratCode ε []
  simp only [List.append_nil] at this
  rw [this]
  rfl


/-! ### Writers -/

theorem unaryCode_pt : ComputableTidilyInPolyTime unaryCode encUnary encBits := by
  unfold unaryCode
  have h : ComputableTidilyInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits :=
    id'.of_enc_eq (fun _ => rfl)
  exact bitsAppend h (const _)

theorem natCode_pt : ComputableTidilyInPolyTime natCode encNat encBits := by
  unfold natCode
  have hb : ComputableTidilyInPolyTime (fun x : ℕ => Nat.bits x) encNat encBits :=
    id'.of_enc_eq (fun _ => rfl)
  exact bitsAppend (unaryCode_pt.comp (length_bits.comp hb)) hb

@[fun_prop]
theorem natCode_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encNat) :
    ComputableTidilyInPolyTime (fun a => natCode (f a)) encIn encBits := natCode_pt.comp hf

theorem intCode_pt : ComputableTidilyInPolyTime intCode encIntBin encBits := by
  unfold intCode
  exact bitsCons intBin_isNeg (natCode_pt.comp intBin_natAbs)

@[fun_prop]
theorem intCode_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℤ}
    (hf : ComputableTidilyInPolyTime f encIn encIntBin) :
    ComputableTidilyInPolyTime (fun a => intCode (f a)) encIn encBits := intCode_pt.comp hf

theorem ratCode_pt : ComputableTidilyInPolyTime ratCode Encoding.encRat encBits := by
  unfold ratCode
  exact bitsAppend (intCode_pt.comp (ComputableInPolyTime.rat_num.tidy))
    (natCode_pt.comp (ComputableInPolyTime.rat_den.tidy))

@[fun_prop]
theorem ratCode_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℚ}
    (hf : ComputableTidilyInPolyTime f encIn Encoding.encRat) :
    ComputableTidilyInPolyTime (fun a => ratCode (f a)) encIn encBits := ratCode_pt.comp hf

/-- Plain-layer form of the ratCode writer. -/
theorem ratCode_polytime : ComputableInPolyTime ratCode Encoding.encRat encBits :=
  ComputableInPolyTime.of_tidy ratCode_pt

/-- Plain-layer form of the unary-code reader: `leadTrue (unaryCode b ++ rest) = b`. -/
theorem leadTrue_polytime : ComputableInPolyTime leadTrue encBits encUnary :=
  ComputableInPolyTime.of_tidy leadTrue_pt

end STOC2027BoolCSP.Approximation.Codec

end

-- ===== Solutions/Sol_e32_Parse.lean =====
section

/-!
# Parsing conjunction-instance codes and writing Gram codes in polynomial time
-/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw

namespace STOC2027BoolCSP.Approximation.E32

open Codec

/-- Read one clause code: `k` natCodes (variables), `k` sign bits, the weight. -/
def readClause (k : ℕ) (s : List Bool × List RawCons) : List Bool × List RawCons :=
  ((readRat ((readTok^[k] (s.1, [])).1.drop k)).2,
    s.2 ++ [(((readTok^[k] (s.1, [])).2, (readTok^[k] (s.1, [])).1.take k),
      (readRat ((readTok^[k] (s.1, [])).1.drop k)).1)])

theorem readClause_pt (k : ℕ) : ComputableTidilyInPolyTime (readClause k)
    (encPair encBits (encList encRawCons)) (encPair encBits (encList encRawCons)) := by
  have hw : ComputableTidilyInPolyTime (fun s : List Bool × List RawCons => s.1)
    (encPair encBits (encList encRawCons)) encBits := fst _ _
  have hr : ComputableTidilyInPolyTime (fun s : List Bool × List RawCons => readTok^[k] (s.1, []))
      (encPair encBits (encList encRawCons)) (encPair encBits (encList encNat)) :=
    iterate_readTok_pt (const k) (hw.prod (const []))
  have hr1 := (fst _ _).comp hr
  have hr2 := (snd _ _).comp hr
  have hk : ComputableTidilyInPolyTime (fun _ : List Bool × List RawCons => k)
    (encPair encBits (encList encRawCons)) encUnary := const k
  have hrr := readRat_pt.comp (bitsDrop' hr1 hk)
  have hel := ((hr2.prod (bitsTake' hr1 hk)).prod ((fst _ _).comp hrr))
  unfold readClause
  exact ((snd _ _).comp hrr).prod (listAppend' (snd _ _) (cons' hel (const [])))

lemma readClause_suffix (k : ℕ) (s : List Bool × List RawCons) : (readClause k s).1 <:+ s.1 :=
  (readRat_suffix _).trans ((List.drop_suffix _ _).trans (iterate_readTok_suffix k _))

lemma readClause_snd (k : ℕ) (s : List Bool × List RawCons) : ∃ e, (readClause k s).2 = s.2 ++ [e] ∧
    (encRawCons e).length ≤ 25 * s.1.length + 8 * k + 10 := by
  refine ⟨_, rfl, ?_⟩
  have h1 := iterate_readTok_pot k (s.1, [])
  have hsuf := (iterate_readTok_suffix k (s.1, [])).length_le
  have h2 := readRat_size ((readTok^[k] (s.1, [])).1.drop k)
  have h3 : ((readTok^[k] (s.1, [])).1.drop k).length ≤ s.1.length := by
    simp only [List.length_drop]; simp only at hsuf; omega
  have h4 : ((readTok^[k] (s.1, [])).1.take k).length ≤ s.1.length := by
    simp only [List.length_take]; simp only at hsuf; omega
  simp only [encRawCons, length_encPair, encBits_apply]
  simp only [encList_nil, List.length_nil] at h1
  omega

/-- Read the clause list: count code, then that many clause codes (at most `|w|`). -/
def clausesRead (k : ℕ) (w : List Bool) : List Bool × List RawCons :=
  (readClause k)^[min w.length (readNat w).1] ((readNat w).2, [])

theorem clausesRead_pt (k : ℕ) : ComputableTidilyInPolyTime (clausesRead k) encBits
    (encPair encBits (encList encRawCons)) := by
  have hc : ComputableTidilyInPolyTime (fun w : List Bool => min w.length (readNat w).1)
      encBits encUnary := by
    have := readNat_pt
    fun_prop
  have hi : ComputableTidilyInPolyTime (fun w : List Bool =>
      (((readNat w).2, []) : List Bool × List RawCons)) encBits
      (encPair encBits (encList encRawCons)) := by
    have := readNat_pt
    fun_prop
  refine (iterate_spec hc hi (readClause_pt k)
    (fun w i st => st.1 <:+ w ∧ st.2.length ≤ i ∧
      ∀ e ∈ st.2, (encRawCons e).length ≤ 25 * w.length + 8 * k + 10)
    (fun w => ⟨readNat_suffix _, by simp, by simp⟩) ?_
    (size := fun w => 2 * w.length + 1 + w.length * (50 * w.length + 16 * k + 21))
    (PolyBounded.of_forall_le (100 + 16 * k) 2 (fun w => by
      simp only [encBits_apply]
      have h1 : w.length ≤ (w.length + 1) ^ 2 := by nlinarith
      have h2 := Nat.mul_le_mul_left k h1
      nlinarith)) ?_).1
  · intro w i st _ ⟨hsuf, hlen, hall⟩
    obtain ⟨e, he, hbd⟩ := readClause_snd k st
    refine ⟨(readClause_suffix k st).trans hsuf, ?_, ?_⟩
    · rw [he]; simp; omega
    · intro x hx
      rw [he, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hall x hx
      · have := hsuf.length_le; omega
  · intro w i st hi ⟨hsuf, hlen, hall⟩
    have hsum : (encList encRawCons st.2).length ≤ st.2.length * (50 * w.length + 16 * k + 21) := by
      rw [length_encList]
      have : ∀ x ∈ st.2.map (fun a => 2 * (encRawCons a).length + 1), x ≤ 50 * w.length + 16 * k + 21 := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        have := hall e he; omega
      simpa using List.sum_le_card_nsmul _ _ this
    have hi' : st.2.length ≤ w.length := by
      have : min w.length (readNat w).1 ≤ w.length := Nat.min_le_left _ _
      omega
    have := Nat.mul_le_mul_right (50 * w.length + 16 * k + 21) hi'
    have := hsuf.length_le
    simp only [length_encPair, encBits_apply]
    omega

/-- After the `natCode k` and the unary variable count. -/
def afterNK (w : List Bool) : List Bool :=
  (readNat w).2.drop (leadTrue (readNat w).2 + 1)

/-- The parser of `C.code ++ ratCode τ`. -/
def parseConj (k : ℕ) (w : List Bool) : RawInst × ℚ :=
  ((leadTrue (readNat w).2, (clausesRead k (afterNK w)).2),
    (readRat (clausesRead k (afterNK w)).1).1)

theorem parseConj_pt (k : ℕ) : ComputableTidilyInPolyTime (parseConj k) encBits
    (encPair Raw.encRawInst Encoding.encRat) := by
  have hrn : ComputableTidilyInPolyTime (fun w : List Bool => (readNat w).2) encBits encBits :=
    (snd _ _).comp readNat_pt
  have hn : ComputableTidilyInPolyTime (fun w : List Bool => leadTrue (readNat w).2) encBits
      encUnary := leadTrue_pt.comp hrn
  have ha : ComputableTidilyInPolyTime afterNK encBits encBits := by
    unfold afterNK
    have h1 : ComputableTidilyInPolyTime (fun w : List Bool => leadTrue (readNat w).2 + 1) encBits
        encUnary := by fun_prop
    exact bitsDrop' hrn h1
  have h := (clausesRead_pt k).comp ha
  have hr := readRat_pt.comp ((fst _ _).comp h)
  unfold parseConj
  exact (hn.prod ((snd _ _).comp h)).prod ((fst _ _).comp hr)

/-- The code of one clause. -/
def clauseCode {k : ℕ} (C : ConjInstance k) (c : Fin C.M) : List Bool :=
  (List.ofFn (C.clause c).vars).flatMap (fun v => natCode v.val) ++
    List.ofFn (C.clause c).sign ++ ratCode (C.w c)

theorem readClause_code {k : ℕ} (C : ConjInstance k) (c : Fin C.M) (rest : List Bool)
    (acc : List RawCons) :
    readClause k (clauseCode C c ++ rest, acc) =
      (rest, acc ++ [((List.ofFn fun j => ((C.clause c).vars j).val, List.ofFn (C.clause c).sign),
        C.w c)]) := by
  have hv : (List.ofFn (C.clause c).vars).flatMap (fun v => natCode v.val) =
      (List.ofFn fun j => ((C.clause c).vars j).val).flatMap natCode := by
    rw [show (List.ofFn fun j => ((C.clause c).vars j).val) = (List.ofFn (C.clause c).vars).map Fin.val
      from (List.map_ofFn).symm, List.flatMap_map]
  have hlen : (List.ofFn fun j => ((C.clause c).vars j).val).length = k := List.length_ofFn
  have hit := iterate_readTok (List.ofFn fun j => ((C.clause c).vars j).val)
    (List.ofFn (C.clause c).sign ++ ratCode (C.w c) ++ rest) []
  rw [hlen] at hit
  unfold readClause clauseCode
  simp only
  rw [hv, List.append_assoc, List.append_assoc, ← List.append_assoc (List.ofFn _) (ratCode _),
    hit]
  simp only [List.nil_append]
  have hs : (List.ofFn (C.clause c).sign).length = k := List.length_ofFn
  rw [List.append_assoc (List.ofFn _) (ratCode _) rest, List.drop_left' hs, List.take_left' hs,
    readRat_ratCode]

theorem iterate_readClause {k : ℕ} (C : ConjInstance k) (l : List (Fin C.M)) (rest : List Bool)
    (acc : List RawCons) :
    (readClause k)^[l.length] (l.flatMap (clauseCode C) ++ rest, acc) =
      (rest, acc ++ l.map fun c =>
        ((List.ofFn fun j => ((C.clause c).vars j).val, List.ofFn (C.clause c).sign), C.w c)) := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc,
      readClause_code, ih]
    simp

theorem parseConj_gen {k : ℕ} (C : ConjInstance k) (rest : List Bool) :
    parseConj k (C.code ++ rest) = (rawConj C, (readRat rest).1) := by
  have hcode : C.code ++ rest = natCode k ++ (unaryCode C.n ++
      (natCode C.M ++ ((List.finRange C.M).flatMap (clauseCode C) ++ rest))) := by
    have hcl : clauseCode C = fun c => (List.ofFn (C.clause c).vars).flatMap (fun v => natCode v.val) ++
        (List.ofFn (C.clause c).sign ++ ratCode (C.w c)) := by
      funext c; simp [clauseCode, List.append_assoc]
    rw [hcl]
    simp only [ConjInstance.code, listCode, List.append_assoc, List.length_finRange]
  have h1 : (readNat (C.code ++ rest)).2 = unaryCode C.n ++
      (natCode C.M ++ ((List.finRange C.M).flatMap (clauseCode C) ++ rest)) := by
    rw [hcode, readNat_natCode]
  have h2 : leadTrue (readNat (C.code ++ rest)).2 = C.n := by
    rw [h1, leadTrue_unaryCode]
  have h3 : afterNK (C.code ++ rest) =
      natCode C.M ++ ((List.finRange C.M).flatMap (clauseCode C) ++ rest) := by
    unfold afterNK
    rw [h2, h1]
    exact List.drop_left' (by simp [unaryCode])
  have hcount : ∀ w : List Bool, w = natCode C.M ++
      ((List.finRange C.M).flatMap (clauseCode C) ++ rest) → min w.length (readNat w).1 = C.M := by
    intro w hw
    rw [hw, readNat_natCode]
    apply Nat.min_eq_right
    have : C.M ≤ ((List.finRange C.M).flatMap (clauseCode C)).length := by
      have : ∀ c, 1 ≤ (clauseCode C c).length := by
        intro c; simp only [clauseCode, List.length_append, ratCode, intCode, List.length_cons]
        omega
      calc C.M = (List.finRange C.M).length := (List.length_finRange).symm
        _ ≤ _ := by
          clear hw hcode h1 h2 h3
          induction (List.finRange C.M) with
          | nil => simp
          | cons c l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]
                           have := this c; omega
    simp only [List.length_append]; omega
  have hcr : clausesRead k (afterNK (C.code ++ rest)) =
      (rest, (List.finRange C.M).map fun c =>
        ((List.ofFn fun j => ((C.clause c).vars j).val, List.ofFn (C.clause c).sign), C.w c)) := by
    unfold clausesRead
    rw [hcount _ h3, h3, readNat_natCode]
    have := iterate_readClause C (List.finRange C.M) (rest) []
    rw [List.length_finRange] at this
    simpa using this
  unfold parseConj
  rw [hcr, h2]
  simp [rawConj, List.ofFn_eq_map]

theorem parseConj_code {k : ℕ} (C : ConjInstance k) (τ : ℚ) :
    parseConj k (C.code ++ ratCode τ) = (rawConj C, τ) := by
  rw [parseConj_gen]
  have hr : readRat (ratCode τ) = (τ, []) := by simpa using readRat_ratCode τ []
  rw [hr]

/-- Writing a raw matrix row by row as rational codes. -/
def encM (M : RawMat) : List Bool := M.flatMap fun row => row.flatMap ratCode

theorem encM_pt : Turing.MultiTapeTM.ComputableInPolyTime encM encRawMat encBits := by
  have hrow : ComputableTidilyInPolyTime (fun row : List ℚ => row.flatMap ratCode)
      (encList Encoding.encRat) encBits :=
    flatMapToBitsWithInput (f := fun _ q => ratCode q) id' (ratCode_pt.comp (snd _ _))
  exact .of_tidy (flatMapToBitsWithInput (f := fun _ (row : List ℚ) => row.flatMap ratCode) id'
    (hrow.comp (snd _ _)))

theorem encM_rawGram {n M : ℕ} (G : Matrix (Idx n M) (Idx n M) ℚ) :
    encM (rawGram G) = gramCode G := by
  simp [encM, rawGram, gramCode, List.flatMap_map]



lemma haltsWithin_mono {M : CoinMachine} {input tape out : List Bool} {T T' : ℕ}
    (h : M.HaltsWithin input tape T out) (hT : T ≤ T') : M.HaltsWithin input tape T' out := by
  obtain ⟨s, c, hs, h1, h2, h3⟩ := h
  exact ⟨s, c, hs.trans hT, h1, h2, h3⟩

lemma eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; omega
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)


end STOC2027BoolCSP.Approximation.E32

end

-- ===== Solutions/Sol_e32_Mach.lean =====
section

open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw



open STOC2027BoolCSP.Approximation.E32 in
theorem solution (k : ℕ) (hk : 5 ≤ k) :
    ∃ (Mach : CoinMachine) (P : Polynomial ℕ), ∀ C : ConjInstance k, C.Normalized →
      ∀ τ : ℚ, 0 < τ → τ ≤ 1 →
        Mach.HaltsWithin (C.code ++ ratCode τ) []
          (P.eval (1 + (C.code ++ ratCode τ).length + precBits τ))
          (gramCode (SDPSolver.sdpSolve C τ)) := by
  obtain ⟨f, hf, hspec⟩ := Raw.sdp_polytime k hk
  have hF : Turing.MultiTapeTM.ComputableInPolyTime (fun w => encM (f (parseConj k w)))
      (Function.Embedding.refl _) (Function.Embedding.refl _) :=
    encM_pt.comp (hf.comp (Turing.MultiTapeTM.ComputableInPolyTime.of_tidy (parseConj_pt k)))
  obtain ⟨M, p, hM⟩ := det_machine_of_polytime _ hF
  refine ⟨M, p, fun C hC τ hτ hτ1 => ?_⟩
  have h := hM (C.code ++ ratCode τ)

  rw [parseConj_code, hspec C hC τ hτ hτ1, encM_rawGram] at h
  exact haltsWithin_mono h (eval_mono p (by omega))

end
