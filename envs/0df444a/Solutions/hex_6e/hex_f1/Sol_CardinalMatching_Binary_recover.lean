-- Prove2me | solution 1 for CardinalMatching.Binary.recover
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:27:49.251938+00:00
-- url     : https://prove2.me/submissions/09f6202f-bb20-4b7d-84db-51f6de57ce25

import Mathlib
import Definitions.hex_78.hex_87.Def_CardinalMatching_Binary_Matrices
import Definitions.hex_ef.hex_69.Def_CardinalMatching_encRatMatrix
import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists




/-!
Total parsers and printers for the binary codes of CardinalMatching.
The polynomial-time certificates use the public complexitylib and BuhaiPapers definitions.
The composition of rational field operations and the item loop are adapted from
LinearChoresCLS.Codec (Def_LinearChoresCLS_LinearNashCodec, Apache-2.0).
-/
namespace CardinalMatching.Binary
open Turing.MultiTapeTM QAlgorithms.LocalHamiltonian
open LinearChoresCLS.Codec (parseN parseN_spec parseN_poly parseN_rest_le)

@[simp] theorem vector_length {n : ℕ} (v : Fin n → ℚ) : (vector v).length = n := by simp [vector]
@[simp] theorem matrix_length {n : ℕ} (u : Fin n → Fin n → ℚ) : (matrix u).length = n := by simp [matrix]
@[simp] theorem matrix_row {n : ℕ} (u : Fin n → Fin n → ℚ) (i : Fin n) :
    (matrix u).getD i.val [] = vector (u i) := by simp [matrix, List.getD_eq_getElem?_getD]
@[simp] theorem vector_value {n : ℕ} (v : Fin n → ℚ) (j : Fin n) :
    (vector v).getD j.val 0 = v j := by simp [vector, List.getD_eq_getElem?_getD]

theorem writeVec_spec {n : ℕ} (v : Fin n → ℚ) : writeVec (vector v) = encRatVec n v := by
  simp [writeVec, encRatVec, vector, List.flatMap_map]

theorem writeMat_spec {n : ℕ} (u : Fin n → Fin n → ℚ) :
    writeMat (matrix u) = encRatMatrix n u := by
  rw [writeMat, matrix_length, encRatMatrix, List.flatten_eq_flatMap, List.flatMap_assoc]
  simp [matrix, vector, List.flatMap_map]

theorem vector_ofFn {n : ℕ} (v : Fin n → ℚ) : vector v = List.ofFn v :=
  List.ofFn_eq_map.symm
theorem matrix_ofFn {n : ℕ} (u : Fin n → Fin n → ℚ) :
    matrix u = List.ofFn (fun i => List.ofFn (u i)) := by
  simp only [matrix, vector, List.ofFn_eq_map]
theorem writeVec_ofFn {n : ℕ} (v : Fin n → ℚ) : writeVec (List.ofFn v) = encRatVec n v := by
  rw [← vector_ofFn, writeVec_spec]
theorem writeMat_ofFn {n : ℕ} (u : Fin n → Fin n → ℚ) :
    writeMat (List.ofFn (fun i => List.ofFn (u i))) = encRatMatrix n u := by
  rw [← matrix_ofFn, writeMat_spec]

theorem encBin_eq (n : ℕ) : encBin n = frame n.bits ++ [false] := by
  simp [encBin, frame]

def getNat (w : Word) := ofBits (unframe w)
def afterNat (w : Word) := (dropFrame w).tail
def getRat (w : Word) : ℚ :=
  let v := (getNat w.tail : ℚ) / (getNat (afterNat w.tail) : ℚ)
  if w.headD false then -v else v
def afterRat (w : Word) := afterNat (afterNat w.tail)

@[simp] theorem getNat_spec (n : ℕ) (w : Word) : getNat (encBin n ++ w) = n := by
  simp [getNat, encBin_eq, LinearChoresCLS.Codec.ofBits_bits]
@[simp] theorem afterNat_spec (n : ℕ) (w : Word) : afterNat (encBin n ++ w) = w := by
  simp [afterNat, encBin_eq]
theorem afterNat_le (w : Word) : (afterNat w).length ≤ w.length := by
  unfold afterNat
  simp only [List.length_tail]
  exact (Nat.sub_le _ _).trans (length_dropFrame_le _)
theorem afterRat_le (w : Word) : (afterRat w).length ≤ w.length :=
  (afterNat_le _).trans ((afterNat_le _).trans (by simp))

theorem encRat_eq (q : ℚ) :
    encRat q = decide (q.num < 0) :: (encBin q.num.natAbs ++ encBin q.den) := by
  by_cases h : q.num < 0 <;> simp [encRat, QAlgorithms.LocalHamiltonian.encInt, h]

theorem getRat_spec (q : ℚ) (w : Word) : getRat (encRat q ++ w) = q := by
  simp only [getRat, encRat_eq, List.cons_append, List.append_assoc, List.tail_cons,
    List.headD_cons, afterNat_spec, getNat_spec, decide_eq_true_eq]
  rw [← Int.cast_natCast (R := ℚ) q.num.natAbs]
  split
  · rename_i h
    rw [show (q.num.natAbs : ℤ) = -q.num by omega, Int.cast_neg, neg_div, neg_neg, Rat.num_div_den]
  · rename_i h
    rw [show (q.num.natAbs : ℤ) = q.num by omega, Rat.num_div_den]

theorem afterRat_spec (q : ℚ) (w : Word) : afterRat (encRat q ++ w) = w := by
  simp [afterRat, encRat_eq]

def dim (w : Word) := min (afterNat w).length (getNat w)
def readVec (w : Word) := parseN getRat afterRat (dim w) (afterNat w)
def flatRead (w : Word) := parseN getRat afterRat (dim w * dim w) (afterNat w)
def readMat (w : Word) : Mat × Word :=
  ((List.range (dim w)).map (fun i => ((flatRead w).1.drop (i * dim w)).take (dim w)),
    (flatRead w).2)

theorem enc_length (l : List ℚ) (r : Word) : l.length ≤ (l.flatMap encRat ++ r).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append] at ih ⊢
    have h : 0 < (encRat a).length := by rw [encRat_eq]; simp
    omega

theorem readVec_spec (l : List ℚ) (r : Word) : readVec (writeVec l ++ r) = (l,r) := by
  simp only [readVec, dim, writeVec, List.append_assoc, afterNat_spec, getNat_spec,
    min_eq_right (enc_length l r), LinearChoresCLS.Codec.parseN]
  rw [parseN_spec _ _ _ getRat_spec afterRat_spec, List.nil_append]

theorem mat_flat_length {n : ℕ} (u : Fin n → Fin n → ℚ) :
    (matrix u).flatten.length = n*n := by
  simp [matrix, List.length_flatten, List.map_map, Function.comp_def]

theorem dim_spec {n : ℕ} (u : Fin n → Fin n → ℚ) (r : Word) :
    dim (encRatMatrix n u ++ r) = n := by
  rw [← writeMat_spec]
  simp only [dim, writeMat, List.append_assoc, afterNat_spec, getNat_spec, matrix_length]
  apply min_eq_right
  apply le_trans _ (enc_length _ _)
  rw [mat_flat_length]
  exact Nat.le_mul_self _

theorem flatRead_spec {n : ℕ} (u : Fin n → Fin n → ℚ) (r : Word) :
    flatRead (encRatMatrix n u ++ r) = ((matrix u).flatten,r) := by
  rw [flatRead, dim_spec]
  simp only [← writeMat_spec, writeMat, List.append_assoc, afterNat_spec,
    ← mat_flat_length u, LinearChoresCLS.Codec.parseN]
  rw [parseN_spec _ _ _ getRat_spec afterRat_spec, List.nil_append]

theorem recover_rows (n : ℕ) (l : Mat) (h : ∀ v ∈ l, v.length = n) :
    (List.range l.length).map (fun i => (l.flatten.drop (i * n)).take n) = l := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.flatten_cons, Nat.zero_mul, List.drop_zero, List.take_left' (h v (by simp))]
    congr 1
    refine Eq.trans ?_ (ih (fun w hw => h w (by simp [hw])))
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Nat.succ_mul, Nat.add_comm (i*n) n, ← List.drop_drop,
      List.drop_left' (h v (by simp))]

@[simp] theorem readMat_spec {n : ℕ} (u : Fin n → Fin n → ℚ) (r : Word) :
    readMat (encRatMatrix n u ++ r) = (matrix u, r) := by
  simp only [readMat, dim_spec, flatRead_spec]
  have h := recover_rows n (matrix u) (by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    simp)
  rw [matrix_length] at h
  rw [h]

open ComputableTidilyInPolyTime in
theorem encBin_poly : ComputableTidilyInPolyTime encBin encNat encBits := by
  exact (bitsAppend ((bitsFrame encBits).comp natBits) (const [false])).of_enc_eq
    fun n => by rw [encBin_eq]; rfl

open ComputableTidilyInPolyTime in
theorem encRat_poly : ComputableTidilyInPolyTime encRat eQ encBits := by
  have hi := (bitsCons intBin_isNeg (encBin_poly.comp intBin_natAbs)).comp
    (ComputableInPolyTime.rat_num.tidy)
  exact (bitsAppend hi (encBin_poly.comp ComputableInPolyTime.rat_den.tidy)).of_enc_eq
    fun q => by rw [encRat_eq]; rfl

open ComputableTidilyInPolyTime in
theorem getNat_poly : ComputableTidilyInPolyTime getNat encBits encNat :=
  bitsToNat.comp ComputableTidilyInPolyTime.unframe
open ComputableTidilyInPolyTime in
theorem afterNat_poly : ComputableTidilyInPolyTime afterNat encBits encBits :=
  bitsTail.comp ComputableTidilyInPolyTime.dropFrame
open ComputableTidilyInPolyTime in
theorem afterRat_poly : ComputableTidilyInPolyTime afterRat encBits encBits :=
  afterNat_poly.comp (afterNat_poly.comp bitsTail)

theorem getRat_poly : ComputableTidilyInPolyTime getRat encBits eQ := by
  have a := ComputableInPolyTime.rat_natCast' (.of_tidy (getNat_poly.comp ComputableTidilyInPolyTime.bitsTail))
  have b := ComputableInPolyTime.rat_natCast' (.of_tidy
    (getNat_poly.comp (afterNat_poly.comp ComputableTidilyInPolyTime.bitsTail)))
  have v := ComputableInPolyTime.rat_div' a b
  exact ComputableTidilyInPolyTime.cond (ComputableTidilyInPolyTime.headD (encA := encBool) false)
    (ComputableInPolyTime.rat_neg' v).tidy v.tidy

theorem dim_poly : ComputableTidilyInPolyTime dim encBits encUnary :=
  (ComputableInPolyTime.binary_min_unary' (.of_tidy (ComputableTidilyInPolyTime.length_bits.comp
    afterNat_poly)) (.of_tidy getNat_poly)).tidy

theorem readVec_poly : ComputableInPolyTime readVec encBits (encPair eVec encBits) :=
  .of_tidy (parseN_poly _ _ getRat_poly afterRat_poly afterRat_le dim_poly afterNat_poly)
theorem flatRead_poly : ComputableInPolyTime flatRead encBits (encPair eVec encBits) :=
  .of_tidy (parseN_poly _ _ getRat_poly afterRat_poly afterRat_le
    (ComputableTidilyInPolyTime.unary_mul.comp (dim_poly.prod dim_poly)) afterNat_poly)

open ComputableTidilyInPolyTime in
theorem writeVec_poly : ComputableInPolyTime writeVec eVec encBits :=
  .of_tidy (bitsAppend (encBin_poly.comp (unary_to_binary.comp (length_list eQ)))
    (flatMapToBitsWithInput id' (encRat_poly.comp (snd _ _))))
open ComputableTidilyInPolyTime in
theorem writeMat_poly : ComputableInPolyTime writeMat eMat encBits := by
  refine .of_tidy (bitsAppend (encBin_poly.comp (unary_to_binary.comp (length_list eVec))) ?_)
  exact flatMapToBitsWithInput (flatten eQ) (encRat_poly.comp (snd _ _))

open ComputableTidilyInPolyTime in
theorem readMat_poly : ComputableInPolyTime readMat encBits (encPair eMat encBits) := by
  have hd := dim_poly.comp (fst encBits encUnary)
  have hf := (fst eVec encBits).comp (flatRead_poly.tidy.comp (fst encBits encUnary))
  exact .of_tidy (prod (mapWithInput (f := fun w i => ((flatRead w).1.drop
    (i * dim w)).take (dim w)) (range.comp dim_poly)
    (listTakeWithInput (listDropWithInput hf (unary_mul.comp ((snd encBits encUnary).prod hd))) hd))
    ((snd eVec encBits).comp flatRead_poly.tidy))
end CardinalMatching.Binary










namespace CMWeak

abbrev Cut := List ℚ × ℚ
abbrev Sys := ℕ × ℕ × List Cut

def coeff (a : Cut) (j : ℕ) : ℚ := a.1.getD j 0

def readQ (b : ℕ) (h : List Cut) (j : ℕ) : ℚ :=
  (h.map fun a => coeff a j).sum / ((b:ℚ) * b)

def test (b d : ℕ) (h : List Cut) (a : Cut) : Bool :=
  decide (a.2 + 1/(b:ℚ) < ((List.range d).map fun j => coeff a j * (-readQ b h j)).sum)

def step (s : Sys) (h : List Cut) : List Cut :=
  (s.2.2.find? (test s.1 s.2.1 h)).elim h (fun a => a :: h)

def steps (b : ℕ) := b*b*b*b

def solve (s : Sys) : List Cut := (step s)^[steps s.1] []

def vector (s : Sys) (j : ℕ) : ℚ := -readQ s.1 (solve s) j

open Finset
set_option maxHeartbeats 1500000

private lemma sum_range {d : ℕ} (f : ℕ → ℚ) :
    (((List.range d).map f).sum : ℝ) = ∑ j : Fin d, (f j : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (f i : ℝ))]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Rat.cast_add, ih, Finset.sum_range_succ]
    simp

private noncomputable def energy (b d : ℕ) (z : Fin d → ℝ) (h : List Cut) :=
  ∑ j : Fin d, ((readQ b h j : ℝ) + z j)^2

theorem feasible {b d : ℕ} {A : List Cut} (hb : 1 ≤ b) (z : Fin d → ℝ)
    (hz : ∑ j, (z j)^2 ≤ b)
    (ha : ∀ a ∈ A, ∑ j : Fin d, (coeff a j : ℝ)^2 ≤ b)
    (hgood : ∀ a ∈ A, ∑ j : Fin d, (coeff a j : ℝ) * z j ≤ (a.2 : ℝ)) :
    ∀ a ∈ A, ∑ j : Fin d, (coeff a j : ℝ) * (vector (b,d,A) j : ℝ) ≤
      (a.2 : ℝ) + 1/(b:ℝ) := by
  let s := (b,d,A)
  have hbp : 0 < (b:ℝ) := by positivity
  have spec (h : List Cut) (a : Cut) :
      test b d h a = true ↔ (a.2:ℝ) + 1/(b:ℝ) <
        ∑ j : Fin d, (coeff a j : ℝ) * (-(readQ b h j : ℝ)) := by
    unfold test
    rw [decide_eq_true_eq, ← Rat.cast_lt (K := ℝ), sum_range]
    push_cast
    rfl
  have dec (h : List Cut) (a : Cut) (ham : a ∈ A) (hat : test b d h a = true) :
      energy b d z (a :: h) < energy b d z h - 1/(b:ℝ)^3 := by
    let r := (1:ℝ) / (b*b:ℝ)
    have hr : 0 < r := by unfold r; positivity
    have hdot : ∑ j : Fin d, (coeff a j : ℝ) * ((readQ b h j : ℝ) + z j) < -(1/(b:ℝ)) := by
      simp only [mul_add, sum_add_distrib]
      have ht := (spec h a).mp hat
      simp only [mul_neg, sum_neg_distrib] at ht
      linarith [hgood a ham]
    have eq : energy b d z (a::h) = energy b d z h +
        2*r*(∑ j : Fin d, (coeff a j : ℝ) * ((readQ b h j : ℝ) + z j)) +
        r^2 * ∑ j : Fin d, (coeff a j : ℝ)^2 := by
      unfold energy
      rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      simp only [readQ, List.map_cons, List.sum_cons, Rat.cast_div, Rat.cast_add,
        Rat.cast_mul, Rat.cast_natCast, r]
      ring
    have eq' : 2*r*(-(1/(b:ℝ))) + r^2*b = -(1/(b:ℝ)^3) := by
      unfold r
      field_simp
      ring
    linarith only [eq, eq', mul_lt_mul_of_pos_left hdot (show 0 < 2*r by positivity),
      mul_le_mul_of_nonneg_left (ha a ham) (sq_nonneg r)]
  have finish : ∀ k : ℕ, ∀ h : List Cut, energy b d z h ≤ k * (1/(b:ℝ)^3) →
      A.find? (test b d ((step s)^[k] h)) = none := by
    intro k
    induction k with
    | zero =>
      intro h he
      simp only [Function.iterate_zero_apply]
      cases hfind : A.find? (test b d h) with
      | none => rfl
      | some a =>
        have hlt := dec h a (List.mem_of_find?_eq_some hfind) (List.find?_some hfind)
        have hn : 0 ≤ energy b d z (a::h) := sum_nonneg fun _ _ => sq_nonneg _
        simp at he
        linarith [show (0:ℝ) < 1/(b:ℝ)^3 by positivity]
    | succ k ih =>
      intro h he
      cases hfind : A.find? (test b d h) with
      | none =>
        have eq : step s h = h := by simp [s, step, hfind]
        rw [Function.iterate_fixed eq]
        exact hfind
      | some a =>
        have hlt := dec h a (List.mem_of_find?_eq_some hfind) (List.find?_some hfind)
        have eq : step s h = a::h := by simp [s, step, hfind]
        rw [Function.iterate_succ_apply, eq]
        apply ih
        push_cast at he
        linarith
  have hzero : energy b d z [] ≤ (steps b : ℝ) * (1/(b:ℝ)^3) := by
    have eq : (steps b : ℝ) * (1/(b:ℝ)^3) = b := by
      unfold steps
      push_cast
      field_simp
    rw [eq]
    simpa [energy, readQ] using hz
  intro a ha'
  have hnone := finish (steps b) [] hzero
  have ht : ¬ test b d (solve s) a = true := (List.find?_eq_none.mp hnone) _ ha'
  have hle := le_of_not_gt (mt (spec (solve s) a).mpr ht)
  simpa only [vector, Rat.cast_neg, s] using hle

end CMWeak





namespace CMWeak

open Turing.MultiTapeTM
open Encoding (encRat)

abbrev eCut := encPair (encList encRat) encRat
abbrev eCuts := encList eCut
abbrev eSys := encPair encUnary (encPair encUnary eCuts)

set_option maxHeartbeats 1500000

@[fun_prop] theorem coeff_poly {α : Type} {input : α ↪ List Bool}
    {a : α → Cut} {j : α → ℕ}
    (ha : ComputableInPolyTime a input eCut) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x => coeff (a x) (j x)) input encRat := by
  unfold coeff
  fun_prop

theorem unaryRat {α : Type} {input : α ↪ List Bool} {b : α → ℕ}
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => (b x : ℚ)) input encRat :=
  ComputableInPolyTime.rat_natCast' (.of_tidy (ComputableTidilyInPolyTime.unary_to_binary.comp hb.tidy))

@[fun_prop] theorem readQ_poly {α : Type} {input : α ↪ List Bool}
    {b j : α → ℕ} {h : α → List Cut}
    (hb : ComputableInPolyTime b input encUnary) (hh : ComputableInPolyTime h input eCuts)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x => readQ (b x) (h x) (j x)) input encRat := by
  unfold readQ
  exact ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_sum' (.of_tidy
      (ComputableTidilyInPolyTime.mapWithInput (f := fun x a => coeff a (j x)) hh.tidy
        (coeff_poly (ComputableInPolyTime.snd input eCut)
          (hj.comp (ComputableInPolyTime.fst input eCut))).tidy)))
    (ComputableInPolyTime.rat_mul' (unaryRat hb) (unaryRat hb))

@[fun_prop] theorem test_poly {α : Type} {input : α ↪ List Bool}
    {b d : α → ℕ} {h : α → List Cut} {a : α → Cut}
    (hb : ComputableInPolyTime b input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hh : ComputableInPolyTime h input eCuts) (ha : ComputableInPolyTime a input eCut) :
    ComputableInPolyTime (fun x => test (b x) (d x) (h x) (a x)) input encBool := by
  unfold test
  have hq := unaryRat hb
  fun_prop

theorem step_poly : ComputableInPolyTime (fun p : Sys × List Cut => step p.1 p.2)
    (encPair eSys eCuts) eCuts := by
  have htest : ComputableInPolyTime (fun p : (Sys × List Cut) × Cut =>
      test p.1.1.1 p.1.1.2.1 p.1.2 p.2) (encPair (encPair eSys eCuts) eCut) encBool := by
    fun_prop
  have hlist : ComputableInPolyTime (fun p : Sys × List Cut => p.1.2.2) (encPair eSys eCuts)
      eCuts := by fun_prop
  have hcons : ComputableInPolyTime (fun p : (Sys × List Cut) × Cut => p.2 :: p.1.2)
      (encPair (encPair eSys eCuts) eCut) eCuts := by fun_prop
  exact .of_tidy (ComputableTidilyInPolyTime.optionElimWithInput
    (body := fun (p : Sys × List Cut) (a : Cut) => a :: p.2)
    (ComputableTidilyInPolyTime.findWithInput
      (test := fun (p : Sys × List Cut) a => test p.1.1 p.1.2.1 p.2 a) hlist.tidy htest.tidy)
    (ComputableTidilyInPolyTime.snd eSys eCuts) hcons.tidy)

theorem step_growth (s : Sys) (h : List Cut) :
    (eCuts (step s h)).length ≤ (eCuts h).length + (eCuts s.2.2).length := by
  unfold step
  cases hf : s.2.2.find? (test s.1 s.2.1 h) with
  | none => simp
  | some a =>
    have hsub := length_encList_sublist eCut (List.singleton_sublist.mpr (List.mem_of_find?_eq_some hf))
    simp [eCuts, length_encList] at hsub ⊢
    omega

theorem solve_poly : ComputableInPolyTime solve eSys eCuts := by
  have hcount : ComputableInPolyTime (fun s : Sys => steps s.1) eSys encUnary := by
    unfold steps
    fun_prop
  have hlist : ComputableInPolyTime (fun s : Sys => s.2.2) eSys eCuts := by fun_prop
  exact .of_tidy (ComputableTidilyInPolyTime.iterateWithInput_of_bounded_growth
    (step := step) (growth := fun s => (eCuts s.2.2).length)
    hcount.tidy (ComputableTidilyInPolyTime.const []) step_poly.tidy
    ⟨hlist.tidy.polyBounded_length, step_growth⟩)

@[fun_prop] theorem vector_poly {α : Type} {input : α ↪ List Bool}
    {s : α → Sys} {j : α → ℕ}
    (hs : ComputableInPolyTime s input eSys) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x => vector (s x) (j x)) input encRat :=
  ComputableInPolyTime.rat_neg' (readQ_poly
    ((ComputableInPolyTime.fst encUnary (encPair encUnary eCuts)).comp hs) (solve_poly.comp hs) hj)

end CMWeak




namespace CardinalMatching.Binary

namespace PriceLP
open Turing.MultiTapeTM
open CMWeak (Cut eCut eCuts eSys coeff)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def entry (m : Mat) (i j : ℕ) := (m.getD i []).getD j 0

def gap (u y : Mat) (i j : ℕ) : ℚ :=
  entry u i j - ((List.range u.length).map fun l => entry u i l * entry y i l).sum -
    6 / (u.length : ℚ)

def cap (n : ℕ) := 1000 * n * n * n * n * n

def pack (n : ℕ) (r a : ℕ → ℚ) (b : ℚ) : Cut :=
  ((List.range n).map r ++ (List.range n).map a, b)
def aCut (n i : ℕ) :=
  pack n (fun _ => 0) (fun k => if k = i then -1 else 0) (-(1/4))
def rCut (n j : ℕ) :=
  pack n (fun k => if k = j then -1 else 0) (fun _ => 0) 0
def costCut (n : ℕ) (y : Mat) (i : ℕ) :=
  pack n (entry y i) (fun _ => 0) 1
def uCut (u y : Mat) (i j : ℕ) :=
  pack u.length (fun k => if k = j then -1 else 0)
    (fun k => if k = i then gap u y i j else 0) (-1)

def cuts (u y : Mat) : List Cut :=
  let n := u.length
  let ids := List.range n
  ids.map (aCut n) ++ ids.map (rCut n) ++ ids.map (costCut n y) ++
    (ids.map fun i => ids.map (uCut u y i)).flatten

def system (w : Mat × Mat) : CMWeak.Sys :=
  (cap w.1.length, w.1.length + w.1.length, cuts w.1 w.2)

def prices (w : Mat × Mat) : List ℚ := (List.range w.1.length).map (CMWeak.vector (system w))

@[fun_prop] theorem entry_poly {α : Type} {input : α ↪ List Bool}
    {m : α → Mat} {i j : α → ℕ}
    (hm : ComputableInPolyTime m input eMat) (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x => entry (m x) (i x) (j x)) input eQ := by
  unfold entry
  fun_prop

@[fun_prop] theorem gap_poly {α : Type} {input : α ↪ List Bool}
    {u y : α → Mat} {i j : α → ℕ}
    (hu : ComputableInPolyTime u input eMat) (hy : ComputableInPolyTime y input eMat)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x => gap (u x) (y x) (i x) (j x)) input eQ := by
  have hd : ComputableInPolyTime (fun x => (u x).length) input encUnary := by fun_prop
  have hq := CMWeak.unaryRat hd
  unfold gap
  fun_prop

theorem poly_a : ComputableInPolyTime (fun w : Mat × Mat =>
    (List.range w.1.length).map (aCut w.1.length)) (encPair eMat eMat) eCuts := by
  unfold aCut pack
  fun_prop

theorem poly_r : ComputableInPolyTime (fun w : Mat × Mat =>
    (List.range w.1.length).map (rCut w.1.length)) (encPair eMat eMat) eCuts := by
  unfold rCut pack
  fun_prop

theorem poly_cost : ComputableInPolyTime (fun w : Mat × Mat =>
    (List.range w.1.length).map (costCut w.1.length w.2)) (encPair eMat eMat) eCuts := by
  unfold costCut pack
  fun_prop

def spike (n i : ℕ) (c : ℚ) : List ℚ :=
  (List.range n).map fun k => if k = i then c else 0

@[fun_prop] theorem spike_poly {α : Type} {input : α ↪ List Bool}
    {n i : α → ℕ} {c : α → ℚ}
    (hn : ComputableInPolyTime n input encUnary)
    (hi : ComputableInPolyTime i input encUnary)
    (hc : ComputableInPolyTime c input eQ) :
    ComputableInPolyTime (fun x => spike (n x) (i x) (c x)) input eVec := by
  have h : ComputableInPolyTime (fun x : ℕ × ℕ × ℚ => spike x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair encUnary eQ)) eVec := by
    unfold spike
    fun_prop
  exact h.comp (g := fun x => (n x, i x, c x)) (hn.prod (hi.prod hc))

theorem poly_u : ComputableInPolyTime (fun w : (Mat × Mat) × ℕ =>
    (List.range w.1.1.length).map (uCut w.1.1 w.1.2 w.2)) (encPair (encPair eMat eMat) encUnary) eCuts := by
  apply ComputableInPolyTime.mapWithInput (f := fun (w : (Mat × Mat) × ℕ) j => uCut w.1.1 w.1.2 w.2 j)
    (encA := encUnary)
  · fun_prop
  change ComputableInPolyTime (fun w : ((Mat × Mat) × ℕ) × ℕ =>
    (spike w.1.1.1.length w.2 (-1) ++
      spike w.1.1.1.length w.1.2 (gap w.1.1.1 w.1.1.2 w.1.2 w.2), (-1:ℚ))) _ eCut
  let enc := encPair (encPair (encPair eMat eMat) encUnary) encUnary
  have hu : ComputableInPolyTime (fun w : ((Mat × Mat) × ℕ) × ℕ => w.1.1.1)
      enc eMat := by unfold enc; fun_prop
  have hy : ComputableInPolyTime (fun w : ((Mat × Mat) × ℕ) × ℕ => w.1.1.2)
      enc eMat := by unfold enc; fun_prop
  have hi : ComputableInPolyTime (fun w : ((Mat × Mat) × ℕ) × ℕ => w.1.2)
      enc encUnary := by unfold enc; fun_prop
  have hj : ComputableInPolyTime (fun w : ((Mat × Mat) × ℕ) × ℕ => w.2)
      enc encUnary := by unfold enc; fun_prop
  have hn : ComputableInPolyTime (fun w : ((Mat × Mat) × ℕ) × ℕ => w.1.1.1.length)
      enc encUnary := (ComputableInPolyTime.length_list eVec).comp hu
  have hc : ComputableInPolyTime (fun _ : ((Mat × Mat) × ℕ) × ℕ => (-1:ℚ))
      enc eQ := ComputableInPolyTime.const _
  have hs := spike_poly hn hi (gap_poly hu hy hi hj)
  have ht := spike_poly hn hj hc
  exact (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.listAppend' ht.tidy hs.tidy)).prod hc

theorem cuts_poly :
    ComputableInPolyTime (fun w : Mat × Mat => cuts w.1 w.2) (encPair eMat eMat) eCuts := by
  have hids : ComputableInPolyTime (fun w : Mat × Mat => List.range w.1.length)
      (encPair eMat eMat) (encList encUnary) := by fun_prop
  have hu := ComputableInPolyTime.mapWithInput
    (f := fun (w : Mat × Mat) i => (List.range w.1.length).map (uCut w.1 w.2 i)) hids poly_u
  exact .of_tidy <| ComputableTidilyInPolyTime.listAppend'
    (ComputableTidilyInPolyTime.listAppend'
      (ComputableTidilyInPolyTime.listAppend' poly_a.tidy poly_r.tidy)
      poly_cost.tidy)
    ((ComputableTidilyInPolyTime.flatten eCut).comp hu.tidy)

theorem system_poly : ComputableInPolyTime system (encPair eMat eMat) eSys := by
  have hc := cuts_poly
  unfold system cap
  fun_prop

theorem prices_poly : ComputableInPolyTime prices (encPair eMat eMat) eVec := by
  have hs := system_poly
  unfold prices
  fun_prop

@[simp] theorem coeff_first {n : ℕ} (r a : ℕ → ℚ) (b : ℚ) (i : Fin n) :
    coeff (pack n r a b) (Fin.castAdd n i).val = r i := by
  simp [coeff, pack, List.getD_eq_getElem?_getD, List.getElem?_append_left]

@[simp] theorem coeff_last {n : ℕ} (r a : ℕ → ℚ) (b : ℚ) (i : Fin n) :
    coeff (pack n r a b) (Fin.natAdd n i).val = a i := by
  unfold coeff pack
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD]

theorem map_range (n : ℕ) (f : ℕ → ℚ) :
    (List.range n).map f = vector (fun i : Fin n => f i) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [vector]

@[simp] theorem entry_matrix {n : ℕ} (u : Fin n → Fin n → ℚ) (i j : Fin n) :
    entry (matrix u) i j = u i j := by rw [entry, matrix_row, vector_value]

theorem gap_spec {n : ℕ} (u y : Fin n → Fin n → ℚ) (i j : Fin n) :
    (gap (matrix u) (matrix y) i j : ℝ) =
    (u i j : ℝ) - (∑ l, (u i l : ℝ) * (y i l : ℝ)) - 6 / (n : ℝ) := by
  rw [gap, matrix_length, map_range, vector_ofFn, List.sum_ofFn]
  simp

noncomputable def dot {n : ℕ} (c : Cut) (z : Fin (n+n) → ℝ) : ℝ :=
  ∑ j : Fin (n+n), (coeff c j : ℝ) * z j

@[simp] lemma dot_pack {n : ℕ} (r a : ℕ → ℚ) (b : ℚ) (z : Fin (n+n) → ℝ) :
    dot (pack n r a b) z =
      (∑ j : Fin n, (r j : ℝ) * z (Fin.castAdd n j)) +
      (∑ j : Fin n, (a j : ℝ) * z (Fin.natAdd n j)) := by
  unfold dot
  rw [Fin.sum_univ_add]
  simp only [coeff_first, coeff_last]

lemma dot_a {n : ℕ} (i : Fin n) (z : Fin (n+n) → ℝ) :
    dot (aCut n i) z = -z (Fin.natAdd n i) := by
  simp [aCut, Fin.val_inj, apply_ite Rat.cast, ite_mul]
lemma dot_r {n : ℕ} (i : Fin n) (z : Fin (n+n) → ℝ) :
    dot (rCut n i) z = -z (Fin.castAdd n i) := by
  simp [rCut, Fin.val_inj, apply_ite Rat.cast, ite_mul]
lemma dot_cost {n : ℕ} (y : Fin n → Fin n → ℚ) (i : Fin n) (z : Fin (n+n) → ℝ) :
    dot (costCut n (matrix y) i) z = ∑ j : Fin n, z (Fin.castAdd n j) * (y i j : ℝ) := by
  simp [costCut, mul_comm]
lemma dot_u {n : ℕ} (u y : Fin n → Fin n → ℚ) (i j : Fin n) (z : Fin (n+n) → ℝ) :
    dot (uCut (matrix u) (matrix y) i j) z =
    -z (Fin.castAdd n j) + ((u i j : ℝ) - (∑ l, (u i l : ℝ) * (y i l : ℝ)) -
      6 / (n : ℝ)) * z (Fin.natAdd n i) := by
  simp [uCut, Fin.val_inj, apply_ite Rat.cast, ite_mul, gap_spec]

lemma mem_iff {n : ℕ} (u y : Fin n → Fin n → ℚ) (c : Cut) :
    c ∈ cuts (matrix u) (matrix y) ↔
      ((∃ i : Fin n, aCut n i = c) ∨ (∃ i : Fin n, rCut n i = c)) ∨
      (∃ i : Fin n, costCut n (matrix y) i = c) ∨
      (∃ i j : Fin n, uCut (matrix u) (matrix y) i j = c) := by
  have h (f : ℕ → Prop) : (∃ i, i < n ∧ f i) ↔ ∃ i : Fin n, f i :=
    ⟨fun ⟨i, hi, hi'⟩ => ⟨⟨i,hi⟩, hi'⟩, fun ⟨i, hi⟩ => ⟨i, i.isLt, hi⟩⟩
  simp only [cuts, matrix_length, List.mem_append, ← List.flatMap_def, List.mem_flatMap, List.mem_map, List.mem_range]
  simp only [h, or_assoc]

lemma bounded {n : ℕ} (f : Fin (n+n) → ℝ)
    (h₁ : ∀ i : Fin n, |f (Fin.castAdd n i)| ≤ 10 * (n:ℝ)^2)
    (h₂ : ∀ i : Fin n, |f (Fin.natAdd n i)| ≤ 10 * (n:ℝ)^2) :
    ∑ j, (f j)^2 ≤ (cap n : ℝ) := by
  rw [Fin.sum_univ_add]
  refine le_trans (add_le_add (Finset.sum_le_sum (fun i _ => sq_le_sq.mpr
    ((h₁ i).trans (le_abs_self _)))) (Finset.sum_le_sum (fun i _ => sq_le_sq.mpr
    ((h₂ i).trans (le_abs_self _))))) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cap]
  push_cast
  nlinarith [show (0:ℝ) ≤ (n:ℝ)^5 by positivity]

lemma cut_bounded {n : ℕ} (u y : Fin n → Fin n → ℚ) (hn : 8 ≤ n)
    (hu : ∀ i j, 0 ≤ u i j ∧ u i j ≤ 1)
    (hy : ∀ i j, 0 ≤ y i j) (hr : ∀ i, ∑ j, y i j ≤ 1)
    (c : Cut) (hc : c ∈ cuts (matrix u) (matrix y)) :
    ∑ j : Fin (n+n), (coeff c j : ℝ)^2 ≤ (cap n : ℝ) := by
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hc' : 3 ≤ 10 * (n:ℝ)^2 := by nlinarith
  have hy' (i j : Fin n) : |(y i j : ℝ)| ≤ 10 * (n:ℝ)^2 := by
    rw [abs_of_nonneg (by exact_mod_cast hy i j)]
    have h : y i j ≤ 1 := (Finset.single_le_sum (f := y i) (fun l _ => hy i l)
      (Finset.mem_univ j)).trans (hr i)
    linarith [show (y i j : ℝ) ≤ 1 by exact_mod_cast h]
  have hg (i j : Fin n) : |(gap (matrix u) (matrix y) i j : ℝ)| ≤ 10 * (n:ℝ)^2 := by
    have hW : (∑ l, (u i l : ℝ) * (y i l : ℝ)) ≤ 1 := by
      refine (Finset.sum_le_sum (s := Finset.univ) (g := fun l => (y i l : ℝ)) ?_).trans
        (by exact_mod_cast hr i)
      exact fun l _ => mul_le_of_le_one_left (by exact_mod_cast hy i l) (by exact_mod_cast (hu i l).2)
    have hW' : 0 ≤ ∑ l, (u i l : ℝ) * (y i l : ℝ) := by
      exact Finset.sum_nonneg (fun l _ => mul_nonneg (by exact_mod_cast (hu i l).1)
        (by exact_mod_cast hy i l))
    have hd : (6:ℝ) / n ≤ 1 := (div_le_one (by linarith : 0 < (n:ℝ))).mpr (by linarith)
    have hh : 0 ≤ (u i j : ℝ) ∧ (u i j : ℝ) ≤ 1 := by exact_mod_cast hu i j
    rw [gap_spec, abs_le]
    constructor <;> linarith [show (0:ℝ) ≤ 6 / n by positivity]
  rcases (mem_iff u y c).mp hc with (⟨i,rfl⟩|⟨j,rfl⟩)|⟨i,rfl⟩|⟨i,j,rfl⟩
  · apply bounded
    · intro k; rw [aCut, coeff_first]; norm_num
    · intro k; rw [aCut, coeff_last]; split <;> norm_num; linarith
  · apply bounded
    · intro k; rw [rCut, coeff_first]; split <;> norm_num; linarith
    · intro k; rw [rCut, coeff_last]; norm_num
  · apply bounded
    · intro k; rw [costCut, coeff_first, entry_matrix]; exact hy' _ _
    · intro k; rw [costCut, coeff_last]; norm_num
  · apply bounded
    · intro k; rw [uCut, matrix_length, coeff_first]; split <;> norm_num; linarith
    · intro k; rw [uCut, matrix_length, coeff_last]; split
      · exact hg _ _
      · norm_num

end PriceLP
open PriceLP Turing.MultiTapeTM
end CardinalMatching.Binary

open CardinalMatching CardinalMatching.Binary CardinalMatching.Binary.PriceLP Turing.MultiTapeTM

theorem solution :
    ∃ f : Mat × Mat → List ℚ, ComputableInPolyTime f (encPair eMat eMat) eVec ∧
    ∀ (n : ℕ) (u y : Fin n → Fin n → ℚ), 8 ≤ n → (∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) →
      (∀ i j, 0 ≤ y i j) → (∀ i, ∑ j, y i j ≤ 1) →
      (∃ a r : Fin n → ℝ, (∀ i, 1 / 4 ≤ a i ∧ a i ≤ 5 * (n : ℝ)^2) ∧
        (∀ j, 0 ≤ r j ∧ r j ≤ 10 * (n : ℝ)^2) ∧
        (∀ i, ∑ j, r j * (y i j : ℝ) ≤ 1) ∧
        ∀ i j, 1 + a i * ((u i j : ℝ) - (∑ l, (u i l : ℝ) * (y i l : ℝ)) - 6 / (n : ℝ)) ≤ r j) →
      ∃ (r : Fin n → ℚ) (a : Fin n → ℝ), f (matrix u, matrix y) = vector r ∧
        (∀ i, 1 / 8 ≤ a i) ∧ (∀ j, -(1 / (n:ℝ)) ≤ (r j : ℝ)) ∧
        (∀ i, ∑ j, (r j : ℝ) * (y i j : ℝ) ≤ 1 + 1 / (n:ℝ)) ∧
        ∀ i j, 1 + a i * ((u i j : ℝ) - (∑ l, (u i l : ℝ) * (y i l : ℝ)) - 6 / (n : ℝ)) ≤
          (r j : ℝ) + 1 / (n:ℝ) := by
  refine ⟨prices, prices_poly, ?_⟩
  rintro n u y hn hu hy hr ⟨a,r,ha,hp,hcost,hg⟩
  let z := Fin.append r a
  let A := cuts (matrix u) (matrix y)
  have hz : ∑ j, (z j)^2 ≤ (cap n : ℝ) := by
    apply bounded
    · intro j; unfold z; rw [Fin.append_left, abs_of_nonneg (hp j).1]; exact (hp j).2
    · intro j; unfold z; rw [Fin.append_right, abs_of_nonneg (by linarith [(ha j).1])]
      nlinarith [(ha j).2, sq_nonneg (n:ℝ)]
  have hg' (c : CMWeak.Cut) (hc : c ∈ A) : dot c z ≤ (c.2 : ℝ) := by
    rcases (mem_iff u y c).mp hc with (⟨i,rfl⟩|⟨j,rfl⟩)|⟨i,rfl⟩|⟨i,j,rfl⟩
    · rw [dot_a, show z (Fin.natAdd n i) = a i from Fin.append_right ..]
      norm_num [aCut, pack]
      linarith [(ha i).1]
    · rw [dot_r, show z (Fin.castAdd n j) = r j from Fin.append_left ..]
      norm_num [rCut, pack]
      linarith [(hp j).1]
    · rw [dot_cost]
      simp only [z, Fin.append_left, costCut, pack, Rat.cast_one]
      exact hcost i
    · rw [dot_u, show z (Fin.castAdd n j) = r j from Fin.append_left ..,
        show z (Fin.natAdd n i) = a i from Fin.append_right ..]
      norm_num [uCut, pack]
      linarith [hg i j]
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hcap : n ≤ cap n := by
    unfold cap
    have h1 : 1 ≤ n := by omega
    calc
      _ = 1 * 1 * 1 * 1 * 1 * n := by simp
      _ ≤ _ := by gcongr; omega
  have hb : 1 ≤ cap n := by omega
  have hsmall : (1:ℝ) / cap n ≤ 1 / n :=
    one_div_le_one_div_of_le hn0 (by exact_mod_cast hcap)
  let v := CMWeak.vector (cap n, n+n, A)
  let w : Fin (n+n) → ℝ := fun j => (v j : ℝ)
  have hout (c : CMWeak.Cut) (hc : c ∈ A) : dot c w ≤ (c.2 : ℝ) + 1/n :=
    (CMWeak.feasible hb z hz (cut_bounded u y hn hu hy hr) hg' c hc).trans
      (add_le_add_right hsmall _)
  refine ⟨fun j => v j, fun i => w (Fin.natAdd n i), ?_, ?_, ?_, ?_, ?_⟩
  · unfold prices system
    dsimp only
    rw [matrix_length, map_range]
  · intro i
    have ht := hout (aCut n i) ((mem_iff u y _).mpr (.inl (.inl ⟨i,rfl⟩)))
    rw [dot_a] at ht
    simp only [aCut, pack, Rat.cast_neg, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] at ht
    change (1:ℝ)/8 ≤ w (Fin.natAdd n i)
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8) hn']
  · intro j
    have ht := hout (rCut n j) ((mem_iff u y _).mpr (.inl (.inr ⟨j,rfl⟩)))
    rw [dot_r] at ht
    simp only [rCut, pack, Rat.cast_zero] at ht
    change -(1/(n:ℝ)) ≤ w (Fin.castAdd n j)
    linarith
  · intro i
    have ht := hout (costCut n (matrix y) i) ((mem_iff u y _).mpr (.inr (.inl ⟨i,rfl⟩)))
    rw [dot_cost] at ht
    simp only [costCut, pack, Rat.cast_one] at ht
    exact ht
  · intro i j
    have ht := hout (uCut (matrix u) (matrix y) i j)
      ((mem_iff u y _).mpr (.inr (.inr ⟨i,j,rfl⟩)))
    rw [dot_u] at ht
    simp only [uCut, pack, Rat.cast_neg, Rat.cast_one] at ht
    change 1 + w (Fin.natAdd n i) * _ ≤ w (Fin.castAdd n j) + 1 / n
    linarith

