-- Prove2me | solution 1 for PPADSIS.SubexpSIS.corollary_6_16_rat_pos
-- status  : ACCEPTED   (prove)
-- author  : @arka
-- created : 2026-12-02T20:46:22.668951+00:00
-- url     : https://prove2.me/submissions/09b6a7ed-3979-470d-8f71-7d44c4f8fefa

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_aa.hex_7d.Def_PPADSIS_SubexpSIS_Circuit
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
import Definitions.hex_39.hex_3b.Def_PPADSIS_SubexpSIS_Encoding
import Definitions.hex_20.hex_43.Def_PPADSIS_SubexpSIS_RegularTreeCircuit
import Definitions.hex_77.hex_e4.Def_PPADSIS_SubexpSIS_SIS
import Theorems.hex_a2.hex_2c.Thm_FptBridge_poly_foldl
import Definitions.hex_26.hex_7d.Def_PPADSIS_SubexpSIS_Pebbling
import Definitions.hex_9f.hex_65.Def_PPADSIS_SubexpSIS_RSVL
import Definitions.hex_a3.hex_8f.Def_PPADSIS_SubexpSIS_UUSNARG
import Definitions.hex_e7.hex_1a.Def_PPADSIS_SubexpSIS_SISPuzzle
import Theorems.hex_5d.hex_61.Thm_PPADSIS_SubexpSIS_Compile_uniform_circuits
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_f1.hex_55.Def_PPADSIS_SubexpSIS_KarpReduction
import Definitions.hex_93.hex_2f.Def_CircuitLowerBound_Tab_Frame
import Definitions.hex_75.hex_f1.Def_PPSLattice_PolyTimeOn
import Definitions.hex_9a.hex_1c.Def_PPADSIS_SubexpSIS_Algorithms
import Definitions.hex_b7.hex_41.Def_PPADSIS_SubexpSIS_TreePuzzle
import Definitions.hex_58.hex_70.Def_PPADSIS_SubexpSIS_Assumption
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible


/-! ## Solutions.PolyHelpers -/
section

namespace PPADSIS.SubexpSIS.Compile
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Classical

/-! ### `Poly` helpers -/

section PolyUtil
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

theorem bits_poly : Poly (Nat.bits : ℕ → List Bool) := ⟨PolyProgram.natAsList⟩

theorem app_c [Inhabited β] {f g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x ++ g x) := Poly.comp Poly.list_append (Poly.pair hf hg)
theorem add_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) :=
  Poly.comp Poly.nat_add (Poly.pair hf hg)
theorem sub_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) :=
  Poly.comp Poly.nat_sub (Poly.pair hf hg)
theorem mul_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) :=
  Poly.comp Poly.nat_mul (Poly.pair hf hg)
theorem div_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x / g x) :=
  Poly.comp (f := fun x : ℕ × ℕ => x.1 / x.2) ⟨PolyProgram.natDiv⟩ (Poly.pair hf hg)
theorem mod_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x % g x) :=
  Poly.comp (f := fun x : ℕ × ℕ => x.1 % x.2) ⟨PolyProgram.natMod⟩ (Poly.pair hf hg)
theorem len_c [Inhabited β] {f : α → List β} (hf : Poly f) : Poly (fun x => (f x).length) :=
  Poly.comp Poly.list_length hf
theorem range_c [Inhabited β] {f : α → List β} (hf : Poly f) :
    Poly (fun x => List.range (f x).length) :=
  Poly.comp (f := fun xs : List β => List.range xs.length) (g := f) Poly.list_indices hf
theorem const_c (b : β) : Poly (fun _ : α => b) := Automatic.Poly.const b
theorem getD_c [Inhabited β] (l : List β) (d : β) {f : α → ℕ} (hf : Poly f) : Poly (fun x => l.getD (f x) d) := by
  have : (fun x => l.getD (f x) d) = fun x => l[f x]?.getD d := by funext x; rw [List.getD_eq_getElem?_getD]
  rw [this]; exact Poly.list_getD_comp d (const_c l) hf

theorem encNat_poly : Poly encNat := by
  unfold encNat
  refine app_c ?_ (const_c _)
  exact Poly.list_flatMap (f := fun (_ : ℕ) (b : Bool) => [true, b]) (as := Nat.bits)
    (Poly.comp (f := fun x : Bool × List Bool => x.1 :: x.2) (g := fun p : ℕ × Bool => (true, [p.2]))
      Poly.list_cons (Poly.pair (const_c true)
      (Poly.comp (f := fun x : Bool × List Bool => x.1 :: x.2) (g := fun p : ℕ × Bool => (p.2, []))
        Poly.list_cons (Poly.pair Poly.snd (const_c []))))) bits_poly
theorem encNat_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => encNat (f x)) := Poly.comp encNat_poly hf

theorem pow_c (k : ℕ) {f : α → ℕ} (hf : Poly f) : Poly (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using const_c 1
  | succ k ih => simpa [pow_succ] using mul_c ih hf


/-- Unary lists: `replicate` of a polynomial in the length of a list. -/
theorem rep_len_c [Inhabited β] {f : α → List β} (hf : Poly f) :
    Poly (fun x => List.replicate (f x).length ()) := by
  have : (fun x => List.replicate (f x).length ()) = fun x => (f x).map (fun _ => ()) := by
    funext x; simp [List.map_const']
  rw [this]
  exact Poly.list_map (f := fun (_ : α) (_ : β) => ()) (as := f) (const_c ()) hf

theorem unit_list_eq (l : List Unit) : l = List.replicate l.length () :=
  List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩

theorem rep_mul (a b : ℕ) :
    List.replicate (a * b) () = (List.replicate a ()).flatMap (fun _ => List.replicate b ()) := by
  rw [unit_list_eq ((List.replicate a ()).flatMap (fun _ => List.replicate b ()))]
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

theorem rep_peval_c [Inhabited β] (p : Polynomial ℕ) {f : α → List β} (hf : Poly f) :
    Poly (fun x => List.replicate (p.eval (f x).length) ()) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : (fun x => List.replicate ((p + q).eval (f x).length) ()) =
        fun x => List.replicate (p.eval (f x).length) () ++ List.replicate (q.eval (f x).length) () := by
      funext x; rw [Polynomial.eval_add, List.replicate_add]
    rw [e]; exact app_c hp hq
  | monomial k a =>
    have hlen : Poly (fun p : α × Unit => List.replicate (f p.1).length ()) :=
      Poly.comp (f := fun x => List.replicate (f x).length ()) (g := Prod.fst) (rep_len_c hf) Poly.fst
    have hpow : Poly (fun x => List.replicate ((f x).length ^ k) ()) := by
      induction k with
      | zero => simpa using const_c [()]
      | succ k ih =>
        have e : (fun x => List.replicate ((f x).length ^ (k + 1)) ()) =
            fun x => (List.replicate ((f x).length ^ k) ()).flatMap (fun _ => List.replicate (f x).length ()) := by
          funext x; rw [pow_succ, rep_mul]
        rw [e]
        exact Poly.list_flatMap (f := fun x (_ : Unit) => List.replicate (f x).length ())
          (as := fun x => List.replicate ((f x).length ^ k) ()) hlen ih
    have e : (fun x => List.replicate ((Polynomial.monomial k a).eval (f x).length) ()) =
        fun x => (List.replicate a ()).flatMap (fun _ => List.replicate ((f x).length ^ k) ()) := by
      funext x; rw [Polynomial.eval_monomial, rep_mul]
    rw [e]
    exact Poly.list_flatMap (f := fun x (_ : Unit) => List.replicate ((f x).length ^ k) ())
      (as := fun _ => List.replicate a ())
      (Poly.comp (f := fun x => List.replicate ((f x).length ^ k) ()) (g := Prod.fst) hpow Poly.fst) (const_c _)

end PolyUtil

attribute [fun_prop] add_c sub_c mul_c div_c mod_c len_c encNat_c const_c app_c

section T
variable {α : Type} [Coding α]

@[fun_prop] theorem and_c {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Poly (fun x => decide (p x))) (hq : Poly (fun x => decide (q x))) :
    Poly (fun x => decide (p x ∧ q x)) := by
  have : (fun x => decide (p x ∧ q x)) = fun x => (decide (p x) && decide (q x)) := by funext x; simp
  rw [this]; exact Poly.comp Poly.bool_and (Poly.pair hp hq)


end T


section More
variable {α β : Type} [Coding α] [Coding β]

@[fun_prop] theorem cons_c {f : α → β} {g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x :: g x) :=
  Poly.comp (f := fun x : β × List β => x.1 :: x.2) (g := fun x => (f x, g x)) Poly.list_cons (Poly.pair hf hg)
@[fun_prop] theorem nil_c : Poly (fun _ : α => ([] : List β)) := const_c []
@[fun_prop] theorem getD_cc [Inhabited β] (l : List β) (d : β) {f : α → ℕ} (hf : Poly f) :
    Poly (fun x => l.getD (f x) d) := getD_c l d hf
@[fun_prop] theorem min_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => min (f x) (g x)) := by
  have : (fun x => min (f x) (g x)) = fun x => if f x ≤ g x then f x else g x := by funext x; split_ifs <;> omega
  rw [this]; exact Poly.ite_prop (Poly.nat_le_comp hf hg) hf hg
@[fun_prop] theorem max_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => max (f x) (g x)) := by
  have : (fun x => max (f x) (g x)) = fun x => if f x ≤ g x then g x else f x := by funext x; split_ifs <;> omega
  rw [this]; exact Poly.ite_prop (Poly.nat_le_comp hf hg) hg hf
@[fun_prop] theorem eqtrue_c {f : α → Bool} (hf : Poly f) : Poly (fun x => decide (f x = true)) := by
  simpa using hf
@[fun_prop] theorem fst_c {γ : Type} [Coding γ] {f : α → β × γ} (hf : Poly f) : Poly (fun x => (f x).1) :=
  Poly.comp Poly.fst hf
@[fun_prop] theorem snd_c {γ : Type} [Coding γ] {f : α → β × γ} (hf : Poly f) : Poly (fun x => (f x).2) :=
  Poly.comp Poly.snd hf

end More

end PPADSIS.SubexpSIS.Compile

end

/-! ## Solutions.U6_pz -/
section

/-! # Corollary 6.16, part 21: polynomial-time integer arithmetic and range sums -/

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset

section
variable {α : Type} [Coding α]

theorem int_add : Poly (fun x : ℤ × ℤ => x.1 + x.2) := ⟨PolyProgram.intAdd⟩
theorem int_mul : Poly (fun x : ℤ × ℤ => x.1 * x.2) := ⟨PolyProgram.intMul⟩
theorem int_sub : Poly (fun x : ℤ × ℤ => x.1 - x.2) := ⟨PolyProgram.intSub⟩
theorem int_neg : Poly (fun x : ℤ => -x) := ⟨PolyProgram.intNeg⟩
theorem int_eq : Poly (fun x : ℤ × ℤ => decide (x.1 = x.2)) := ⟨PolyProgram.intEQ⟩
theorem int_lt : Poly (fun x : ℤ × ℤ => decide (x.1 < x.2)) := ⟨PolyProgram.intLT⟩
theorem int_ofNat : Poly (fun x : ℕ => (x : ℤ)) := ⟨PolyProgram.intOfNat⟩
theorem int_natAbs : Poly (fun x : ℤ => x.natAbs) := ⟨PolyProgram.intAbs⟩

theorem iadd_c {f g : α → ℤ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) := Poly.comp int_add (Poly.pair hf hg)
theorem imul_c {f g : α → ℤ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) := Poly.comp int_mul (Poly.pair hf hg)
theorem isub_c {f g : α → ℤ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) := Poly.comp int_sub (Poly.pair hf hg)
theorem ineg_c {f : α → ℤ} (hf : Poly f) : Poly (fun x => -f x) := Poly.comp int_neg hf
theorem ieq_c {f g : α → ℤ} (hf : Poly f) (hg : Poly g) : Poly (fun x => decide (f x = g x)) := Poly.comp int_eq (Poly.pair hf hg)
theorem ilt_c {f g : α → ℤ} (hf : Poly f) (hg : Poly g) : Poly (fun x => decide (f x < g x)) := Poly.comp int_lt (Poly.pair hf hg)
theorem iofNat_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => (f x : ℤ)) := Poly.comp int_ofNat hf
theorem inatAbs_c {f : α → ℤ} (hf : Poly f) : Poly (fun x => (f x).natAbs) := Poly.comp int_natAbs hf

theorem ile_c {f g : α → ℤ} (hf : Poly f) (hg : Poly g) : Poly (fun x => decide (f x ≤ g x)) := by
  have : (fun x => decide (f x ≤ g x)) = fun x => !decide (g x < f x) := by
    funext x; rcases le_or_gt (f x) (g x) with h | h
    · simp [h, not_lt.2 h]
    · simp [h, not_le.2 h]
  rw [this]; exact Poly.comp Poly.bool_not (ilt_c hg hf)

theorem int_enc_len (z : ℤ) : (enc z).length = 3 + Nat.size z.natAbs := by
  show (Signed.encode z).length = _
  rw [Signed.encode_length, Nat.size_eq_bits_len]

theorem size_add_le (x y : ℕ) : Nat.size (x + y) ≤ Nat.size x + Nat.size y + 1 := by
  rw [Nat.size_le]
  have h1 := Nat.lt_size_self x
  have h2 := Nat.lt_size_self y
  rw [pow_add, pow_add, pow_one]
  have : 1 ≤ 2 ^ Nat.size x := Nat.one_le_two_pow
  have : 1 ≤ 2 ^ Nat.size y := Nat.one_le_two_pow
  nlinarith

theorem int_add_len (x y : ℤ) : (enc (x + y)).length ≤ (enc x).length + (enc y).length := by
  rw [int_enc_len, int_enc_len, int_enc_len]
  have h := size_add_le x.natAbs y.natAbs
  have h2 : Nat.size (x + y).natAbs ≤ Nat.size (x.natAbs + y.natAbs) := Nat.size_le_size (Int.natAbs_add_le x y)
  omega

theorem finset_sum_list (N : ℕ) (g : ℕ → ℤ) : ∑ l ∈ range N, g l = ((List.range N).map g).sum := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

/-- `List.range (n a)` is polynomial-time when `n a` is bounded by the length of a polynomial-time list. -/
theorem range_bd_c {β : Type} [Coding β] [Inhabited β] {n : α → ℕ} (hn : Poly n) {L : α → List β} (hL : Poly L)
    (hb : ∀ a, n a ≤ (L a).length) : Poly (fun a => List.range (n a)) := by
  have e : (fun a => List.range (n a)) = fun a => (List.range (L a).length).take (n a) := by
    funext a; rw [List.take_range, min_eq_left (hb a)]
  rw [e]
  exact Poly.comp (f := fun x : List ℕ × ℕ => x.1.take x.2) ⟨PolyProgram.listTake enc 0⟩ (Poly.pair (range_c hL) hn)

/-- **Range sums are polynomial-time** (for a polynomially bounded range). -/
theorem sum_range_c {β : Type} [Coding β] [Inhabited β] {f : α × ℕ → ℤ} (hf : Poly f) {n : α → ℕ} (hn : Poly n)
    {L : α → List β} (hL : Poly L) (hb : ∀ a, n a ≤ (L a).length) :
    Poly (fun a => ∑ l ∈ range (n a), f (a, l)) := by
  have e : (fun a => ∑ l ∈ range (n a), f (a, l)) =
      fun a => (List.range (n a)).foldl (fun acc l => if l < n a then acc + f (a, l) else acc) 0 := by
    funext a
    rw [finset_sum_list]
    have : ∀ (L : List ℕ) (acc : ℤ), (∀ l ∈ L, l < n a) →
        L.foldl (fun acc l => if l < n a then acc + f (a, l) else acc) acc = acc + (L.map (fun l => f (a, l))).sum := by
      intro L
      induction L with
      | nil => intro acc _; simp
      | cons l L ih =>
        intro acc hL
        simp only [List.foldl_cons, if_pos (hL l (by simp)), List.map_cons, List.sum_cons]
        rw [ih _ (fun l' hl' => hL l' (by simp [hl']))]; ring
    rw [this _ 0 (fun l hl => List.mem_range.1 hl), zero_add]
  rw [e]
  obtain ⟨Pf⟩ := hf
  obtain ⟨Pn⟩ := hn
  refine FptBridge.poly_foldl_grow (c := 0)
    (D := Pf.sizeBound.comp (2 * Polynomial.X + 2 * Pn.sizeBound + 3))
    ?_ (range_bd_c ⟨Pn⟩ hL hb) (const_c 0) ?_
  · exact Poly.ite_prop (Poly.nat_lt_comp (Poly.comp Poly.snd Poly.snd) (Poly.comp ⟨Pn⟩ Poly.fst))
      (iadd_c (Poly.comp Poly.fst Poly.snd) (Poly.comp ⟨Pf⟩ (Poly.pair Poly.fst (Poly.comp Poly.snd Poly.snd))))
      (Poly.comp Poly.fst Poly.snd)
  · intro a g b
    split_ifs with hb'
    · refine (int_add_len _ _).trans ?_
      simp only [zero_mul, add_zero, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X]
      refine Nat.add_le_add_left ((Pf.length_bound (a, b)).trans (polynomial_eval_mono _ ?_)) _
      show (encodePair enc enc (a, b)).length ≤ _
      rw [encodePair_length]
      have hbb : (enc b).length ≤ Pn.sizeBound.eval (enc a).length := by
        refine le_trans ?_ (Pn.length_bound a)
        show (Nat.bits b).length ≤ (Nat.bits (n a)).length
        rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]; exact Nat.size_le_size hb'.le
      have : (2 : Polynomial ℕ).eval (enc a).length = 2 := by simp
      have h3 : (3 : Polynomial ℕ).eval (enc a).length = 3 := by simp
      simp only [Polynomial.eval_ofNat] at *
      omega
    · simp

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_mat -/
section

/-! # Corollary 6.16, part 1: integer matrices as index functions

Matrices are functions `ℕ → ℕ → ℤ`; a product names its inner dimension. Block stacking is index
arithmetic. All identities here are global function equalities. -/

namespace PPADSIS.SubexpSIS.U6

open Finset

abbrev Mat := ℕ → ℕ → ℤ

/-- Product with inner dimension `k`. -/
def mm (k : ℕ) (A B : Mat) : Mat := fun i j => ∑ l ∈ range k, A i l * B l j

/-- Vertical stacking: the first `r` rows of `A`, then `B`. -/
def vst (r : ℕ) (A B : Mat) : Mat := fun i j => if i < r then A i j else B (i - r) j

/-- Horizontal stacking: the first `c` columns of `A`, then `B`. -/
def hst (c : ℕ) (A B : Mat) : Mat := fun i j => if j < c then A i j else B i (j - c)

/-- The identity of size `n` (zero outside the box). -/
def idm (n : ℕ) : Mat := fun i j => if i = j ∧ i < n then 1 else 0

/-- Scalar multiple. -/
def sm (a : ℤ) (A : Mat) : Mat := fun i j => a * A i j

/-- Shift the columns (drop the first `c`). -/
def cshift (c : ℕ) (A : Mat) : Mat := fun i j => A i (c + j)

/-- Shift the rows (drop the first `r`). -/
def rshift (r : ℕ) (A : Mat) : Mat := fun i j => A (r + i) j

theorem sum_range_mul {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ k ∈ range (a * b), f k = ∑ i ∈ range a, ∑ j ∈ range b, f (i * b + j) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem mm_assoc (k l : ℕ) (A B C : Mat) : mm l (mm k A B) C = mm k A (mm l B C) := by
  funext i j
  simp only [mm, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by ring))

theorem mm_add_left (k : ℕ) (A B C : Mat) : mm k (A + B) C = mm k A C + mm k B C := by
  funext i j; simp only [mm, Pi.add_apply, add_mul, sum_add_distrib]

theorem mm_add_right (k : ℕ) (A B C : Mat) : mm k A (B + C) = mm k A B + mm k A C := by
  funext i j; simp only [mm, Pi.add_apply, mul_add, sum_add_distrib]

theorem mm_neg_left (k : ℕ) (A B : Mat) : mm k (-A) B = -mm k A B := by
  funext i j; simp only [mm, Pi.neg_apply, neg_mul, sum_neg_distrib]

theorem mm_neg_right (k : ℕ) (A B : Mat) : mm k A (-B) = -mm k A B := by
  funext i j; simp only [mm, Pi.neg_apply, mul_neg, sum_neg_distrib]

theorem mm_sub_left (k : ℕ) (A B C : Mat) : mm k (A - B) C = mm k A C - mm k B C := by
  rw [sub_eq_add_neg, mm_add_left, mm_neg_left, ← sub_eq_add_neg]

theorem mm_sub_right (k : ℕ) (A B C : Mat) : mm k A (B - C) = mm k A B - mm k A C := by
  rw [sub_eq_add_neg, mm_add_right, mm_neg_right, ← sub_eq_add_neg]

theorem mm_zero_left (k : ℕ) (B : Mat) : mm k 0 B = 0 := by
  funext i j; simp [mm]

theorem mm_zero_right (k : ℕ) (A : Mat) : mm k A 0 = 0 := by
  funext i j; simp [mm]

theorem mm_sm_left (k : ℕ) (a : ℤ) (A B : Mat) : mm k (sm a A) B = sm a (mm k A B) := by
  funext i j; simp only [mm, sm, mul_sum, mul_assoc]

theorem mm_sm_right (k : ℕ) (a : ℤ) (A B : Mat) : mm k A (sm a B) = sm a (mm k A B) := by
  funext i j; simp only [mm, sm, mul_sum]; refine sum_congr rfl (fun _ _ => by ring)

theorem mm_sum_left {ι : Type*} (s : Finset ι) (k : ℕ) (A : ι → Mat) (B : Mat) :
    mm k (∑ x ∈ s, A x) B = ∑ x ∈ s, mm k (A x) B := by
  funext i j; simp only [mm, Finset.sum_apply, sum_mul]; rw [sum_comm]

theorem mm_sum_right {ι : Type*} (s : Finset ι) (k : ℕ) (A : Mat) (B : ι → Mat) :
    mm k A (∑ x ∈ s, B x) = ∑ x ∈ s, mm k A (B x) := by
  funext i j; simp only [mm, Finset.sum_apply, mul_sum]; rw [sum_comm]

theorem mm_vst (k r : ℕ) (A B C : Mat) : mm k (vst r A B) C = vst r (mm k A C) (mm k B C) := by
  funext i j; simp only [mm, vst]; split_ifs <;> rfl

theorem mm_hst (k c : ℕ) (A B C : Mat) : mm k A (hst c B C) = hst c (mm k A B) (mm k A C) := by
  funext i j; simp only [mm, hst]; split_ifs <;> rfl

theorem mm_split (k1 k2 : ℕ) (A B : Mat) :
    mm (k1 + k2) A B = mm k1 A B + mm k2 (cshift k1 A) (rshift k1 B) := by
  funext i j; simp only [mm, Pi.add_apply, cshift, rshift, sum_range_add]

theorem mm_hst_vst (k1 k2 : ℕ) (A1 A2 B1 B2 : Mat) :
    mm (k1 + k2) (hst k1 A1 A2) (vst k1 B1 B2) = mm k1 A1 B1 + mm k2 A2 B2 := by
  rw [mm_split]
  congr 1
  · funext i j; simp only [mm, hst, vst]
    refine sum_congr rfl (fun l hl => ?_); rw [mem_range] at hl; simp [hl]
  · funext i j; simp only [mm, hst, vst, cshift, rshift]
    refine sum_congr rfl (fun l _ => ?_); simp

theorem vst_add (r : ℕ) (A B C D : Mat) : vst r A B + vst r C D = vst r (A + C) (B + D) := by
  funext i j; simp only [vst, Pi.add_apply]; split_ifs <;> rfl

theorem hst_add (c : ℕ) (A B C D : Mat) : hst c A B + hst c C D = hst c (A + C) (B + D) := by
  funext i j; simp only [hst, Pi.add_apply]; split_ifs <;> rfl

theorem vst_neg (r : ℕ) (A B : Mat) : -vst r A B = vst r (-A) (-B) := by
  funext i j; simp only [vst, Pi.neg_apply]; split_ifs <;> rfl

theorem hst_neg (c : ℕ) (A B : Mat) : -hst c A B = hst c (-A) (-B) := by
  funext i j; simp only [hst, Pi.neg_apply]; split_ifs <;> rfl

theorem vst_sum {ι : Type*} (s : Finset ι) (r : ℕ) (A B : ι → Mat) :
    ∑ x ∈ s, vst r (A x) (B x) = vst r (∑ x ∈ s, A x) (∑ x ∈ s, B x) := by
  funext i j; simp only [vst, Finset.sum_apply]; split_ifs <;> rfl

theorem hst_sum {ι : Type*} (s : Finset ι) (c : ℕ) (A B : ι → Mat) :
    ∑ x ∈ s, hst c (A x) (B x) = hst c (∑ x ∈ s, A x) (∑ x ∈ s, B x) := by
  funext i j; simp only [hst, Finset.sum_apply]; split_ifs <;> rfl

theorem vst_zero (r : ℕ) : vst r (0 : Mat) 0 = 0 := by
  funext i j; simp only [vst]; split_ifs <;> rfl

theorem hst_zero (c : ℕ) : hst c (0 : Mat) 0 = 0 := by
  funext i j; simp only [hst]; split_ifs <;> rfl

theorem sm_sum {ι : Type*} (s : Finset ι) (a : ℤ) (A : ι → Mat) :
    sm a (∑ x ∈ s, A x) = ∑ x ∈ s, sm a (A x) := by
  funext i j; simp only [sm, Finset.sum_apply, mul_sum]

theorem vst_sm (r : ℕ) (a : ℤ) (A B : Mat) : sm a (vst r A B) = vst r (sm a A) (sm a B) := by
  funext i j; simp only [sm, vst]; split_ifs <;> rfl

theorem hst_sm (c : ℕ) (a : ℤ) (A B : Mat) : sm a (hst c A B) = hst c (sm a A) (sm a B) := by
  funext i j; simp only [sm, hst]; split_ifs <;> rfl

theorem sm_neg (a : ℤ) (A : Mat) : sm a (-A) = -sm a A := by
  funext i j; simp only [sm, Pi.neg_apply, mul_neg]

theorem sm_add (a : ℤ) (A B : Mat) : sm a (A + B) = sm a A + sm a B := by
  funext i j; simp only [sm, Pi.add_apply, mul_add]

/-- Product with the identity on the right (inner dimension `n`), for `A` supported in columns
`< n`. -/
theorem mm_idm_right (n : ℕ) (A : Mat) (hA : ∀ i j, n ≤ j → A i j = 0) : mm n A (idm n) = A := by
  funext i j
  simp only [mm, idm]
  by_cases hj : j < n
  · rw [sum_eq_single j]
    · simp [hj]
    · intro b _ hb; simp only [mul_ite, mul_one, mul_zero]; rw [if_neg (fun h => hb h.1)]
    · intro h; exact absurd (mem_range.2 hj) h
  · rw [hA i j (by omega)]
    refine sum_eq_zero (fun l hl => ?_)
    rw [mem_range] at hl
    have : ¬ (l = j ∧ l < n) := fun h => hj (h.1 ▸ h.2)
    simp [this]

theorem mm_idm_left (n : ℕ) (A : Mat) (hA : ∀ i j, n ≤ i → A i j = 0) : mm n (idm n) A = A := by
  funext i j
  simp only [mm, idm]
  by_cases hi : i < n
  · rw [sum_eq_single i]
    · simp [hi]
    · intro b _ hb; simp only [ite_mul, one_mul, zero_mul]; rw [if_neg (fun h => hb h.1.symm)]
    · intro h; exact absurd (mem_range.2 hi) h
  · rw [hA i j (by omega)]
    refine sum_eq_zero (fun l hl => ?_)
    rw [mem_range] at hl
    have : ¬ (i = l ∧ i < n) := fun h => hi (h.1 ▸ hl)
    simp [this]

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_com -/
section

/-! # Corollary 6.16, part 2: commitments and openings (§6.1)

Fix `d > 0`; `L0 = 2d²`, `m = L0·d`, `ℓB = L0·m`. `W, V` are `d × m` matrices (the binary
matrices `G⁻¹(W')`, `G⁻¹(V')`), assumed zero outside their box. Vectors are `ℕ → ℤ`. -/

namespace PPADSIS.SubexpSIS.U6

open Finset

abbrev Vec := ℕ → ℤ

/-- `A` is zero outside the box `r × c`. -/
def Sup (r c : ℕ) (A : Mat) : Prop := ∀ i j, (r ≤ i ∨ c ≤ j) → A i j = 0

section
variable (d : ℕ)

def L0 : ℕ := 2 * d * d
def mC : ℕ := L0 d * d
def lB : ℕ := L0 d * mC d
/-- Length of a vector of height `g`. -/
def len (g : ℕ) : ℕ := L0 d * 2 ^ g

/-- `x ⊗ I_d` (rows `l·d + μ`, columns `ν`). -/
def kI (x : Vec) : Mat := fun r ν => if r % d = ν then x (r / d) else 0

/-- `xᵀ ⊗ I_d`, restricted to the first `ℓ` blocks (columns `l·d + ν`, `l < ℓ`). -/
def tkI (ℓ : ℕ) (x : Vec) : Mat := fun ρ c => if c % d = ρ ∧ c < ℓ * d then x (c / d) else 0

/-- Column-major vectorization of a matrix with `d` rows. -/
def vecM (M : Mat) : Vec := fun k => M (k % d) (k / d)

/-- `BaseCom(x) = W (x ⊗ I_d)`. -/
def bcom (W : Mat) (x : Vec) : Mat := mm (mC d) W (kI d x)

/-- `Node(C0, C1) = BaseCom(vec [C0 | C1])`. -/
def node (W : Mat) (C0 C1 : Mat) : Mat := bcom d W (vecM d (hst d C0 C1))

/-- The vector `x` with its first `k` entries dropped. -/
def vsh (k : ℕ) (x : Vec) : Vec := fun i => x (k + i)

/-- `Com(x)` for `x` of height `g`. -/
def com (W : Mat) : ℕ → Vec → Mat
  | 0, x => bcom d W x
  | g + 1, x => node d W (com W g x) (com W g (vsh (len d g) x))

/-- The compactification columns `J_b` (the half `b` of `J_{2d} = I_{2d} ⊗ vec(I_d)`). -/
def Jb (b : ℕ) : Mat := fun k ν =>
  if ν < d ∧ k / d / d = b * d + ν ∧ (k / d) % d = k % d then 1 else 0

/-- `H_b = V J_b`. -/
def Hb (V : Mat) (b : ℕ) : Mat := mm (mC d) V (Jb d b)

/-- The verification keys `V̄_ℓ` for height `g`. -/
def vbar (V : Mat) : ℕ → Mat
  | 0 => V
  | g + 1 => hst (len d g * d) (mm d (Hb d V 0) (vbar V g)) (mm d (Hb d V 1) (vbar V g))

/-- `B_top = W (I_{L0} ⊗ V)`. -/
def btop (W V : Mat) : Mat := fun ρ c => ∑ ν ∈ range d, W ρ ((c / mC d) * d + ν) * V ν (c % mC d)

/-- `B_bot = −(vec(I_{L0})ᵀ ⊗ I_d)`. -/
def bbot : Mat := fun ρ c =>
  if c / d / L0 d = c / d % L0 d ∧ c % d = ρ ∧ c < lB d then -1 else 0

/-- The bidiagonal verification matrices `B_g`. -/
def bg (W V : Mat) : ℕ → Mat
  | 0 => vst d (btop d W V) (bbot d)
  | g + 1 => vst d (hst (lB d) (btop d W V) 0) (hst (lB d) (vst d (bbot d) 0) (bg W V g))

/-- The base opening `x ⊗ I_m`. -/
def zb (x : Vec) : Mat := fun r c => if r % mC d = c then x (r / mC d) else 0

/-- The opening matrix `Z_x` for `x` of height `g`. -/
def zop (W V : Mat) : ℕ → Vec → Mat
  | 0, x => zb d x
  | g + 1, x =>
    let u := vecM d (hst d (com d W g x) (com d W g (vsh (len d g) x)))
    vst (lB d)
      (hst (len d g * d) (mm d (mm (mC d) (zb d u) (Jb d 0)) (vbar d V g))
        (mm d (mm (mC d) (zb d u) (Jb d 1)) (vbar d V g)))
      (hst (len d g * d) (zop W V g x) (zop W V g (vsh (len d g) x)))

end

/-! ### Index arithmetic -/

theorem idx_div {d l μ : ℕ} (h : μ < d) : (l * d + μ) / d = l := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, zero_add]

theorem idx_mod {d l μ : ℕ} (h : μ < d) : (l * d + μ) % d = μ := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem sum_eq_at {n a : ℕ} (f : ℕ → ℤ) (h : a < n) :
    ∑ j ∈ range n, (if j = a then f j else 0) = f a := by
  rw [sum_ite_eq']; simp [h]

theorem sum_eq_at' {n a : ℕ} (f : ℕ → ℤ) :
    ∑ j ∈ range n, (if j = a then f j else 0) = if a < n then f a else 0 := by
  rw [sum_ite_eq']; simp

section
variable {d : ℕ}

theorem L0_pos (hd : 0 < d) : 0 < L0 d := by unfold L0; positivity
theorem mC_pos (hd : 0 < d) : 0 < mC d := by unfold mC; have := L0_pos hd; positivity
theorem mC_eq : mC d = L0 d * d := rfl
theorem lB_eq : lB d = L0 d * mC d := rfl
theorem len_succ (g : ℕ) : len d (g + 1) = 2 * len d g := by unfold len; ring

/-- `BaseCom` entrywise. -/
theorem bcom_apply (hd : 0 < d) (W : Mat) (x : Vec) (ρ ν : ℕ) :
    bcom d W x ρ ν = if ν < d then ∑ l ∈ range (L0 d), W ρ (l * d + ν) * x l else 0 := by
  unfold bcom mm; rw [mC_eq, sum_range_mul]
  split_ifs with hν
  · refine sum_congr rfl (fun l _ => ?_)
    simp only [kI]
    rw [Finset.sum_eq_single ν]
    · rw [idx_mod hν, idx_div hν]; simp
    · intro b hb hbν; rw [mem_range] at hb; rw [idx_mod hb]; simp [hbν]
    · intro h; exact absurd (mem_range.2 hν) h
  · refine sum_eq_zero (fun l _ => sum_eq_zero (fun μ hμ => ?_))
    rw [mem_range] at hμ; simp only [kI, idx_mod hμ]
    rw [if_neg (by omega)]; ring

theorem bcom_add (hd : 0 < d) (W : Mat) (x y : Vec) : bcom d W (x + y) = bcom d W x + bcom d W y := by
  funext ρ ν; simp only [Pi.add_apply, bcom_apply hd]; split_ifs
  · rw [← sum_add_distrib]; refine sum_congr rfl (fun _ _ => by ring)
  · simp

theorem bcom_smul (hd : 0 < d) (W : Mat) (a : ℤ) (x : Vec) : bcom d W (a • x) = sm a (bcom d W x) := by
  funext ρ ν; simp only [sm, Pi.smul_apply, smul_eq_mul, bcom_apply hd]; split_ifs
  · rw [mul_sum]; refine sum_congr rfl (fun _ _ => by ring)
  · simp

theorem bcom_zero (hd : 0 < d) (W : Mat) : bcom d W 0 = 0 := by
  funext ρ ν; simp only [bcom_apply hd, Pi.zero_apply, mul_zero, sum_const_zero, ite_self]

/-- `BaseCom` only reads the first `L0` entries. -/
theorem bcom_congr (hd : 0 < d) (W : Mat) (x y : Vec) (h : ∀ l < L0 d, x l = y l) :
    bcom d W x = bcom d W y := by
  funext ρ ν; simp only [bcom_apply hd]; split_ifs
  · refine sum_congr rfl (fun l hl => by rw [h l (mem_range.1 hl)])
  · rfl

theorem bcom_sup (hd : 0 < d) (W : Mat) (hW : Sup d (mC d) W) (x : Vec) : Sup d d (bcom d W x) := by
  intro i j hij; rw [bcom_apply hd]; split_ifs with hj
  · refine sum_eq_zero (fun l _ => ?_)
    rw [hW i _ (Or.inl (by omega))]; ring
  · rfl

theorem node_sup (hd : 0 < d) (W : Mat) (hW : Sup d (mC d) W) (C0 C1 : Mat) : Sup d d (node d W C0 C1) :=
  bcom_sup hd W hW _

theorem com_sup (hd : 0 < d) (W : Mat) (hW : Sup d (mC d) W) (g : ℕ) (x : Vec) : Sup d d (com d W g x) := by
  cases g with
  | zero => exact bcom_sup hd W hW x
  | succ g => exact node_sup hd W hW _ _

theorem vecM_add (A B : Mat) : vecM d (A + B) = vecM d A + vecM d B := by
  funext k; simp [vecM]

theorem vecM_sm (a : ℤ) (A : Mat) : vecM d (sm a A) = a • vecM d A := by
  funext k; simp [vecM, sm]

theorem node_add (hd : 0 < d) (W A0 A1 B0 B1 : Mat) :
    node d W (A0 + B0) (A1 + B1) = node d W A0 A1 + node d W B0 B1 := by
  unfold node; rw [← hst_add, vecM_add, bcom_add hd]

theorem node_sm (hd : 0 < d) (W A0 A1 : Mat) (a : ℤ) :
    node d W (sm a A0) (sm a A1) = sm a (node d W A0 A1) := by
  unfold node; rw [← hst_sm, vecM_sm, bcom_smul hd]

theorem node_zero (hd : 0 < d) (W : Mat) : node d W 0 0 = 0 := by
  unfold node; rw [hst_zero]
  have : vecM d (0 : Mat) = 0 := by funext k; rfl
  rw [this, bcom_zero hd]

theorem com_add (hd : 0 < d) (W : Mat) (g : ℕ) (x y : Vec) :
    com d W g (x + y) = com d W g x + com d W g y := by
  induction g generalizing x y with
  | zero => exact bcom_add hd W x y
  | succ g ih =>
    simp only [com]
    have : vsh (len d g) (x + y) = vsh (len d g) x + vsh (len d g) y := rfl
    rw [this, ih, ih, node_add hd]

theorem com_smul (hd : 0 < d) (W : Mat) (g : ℕ) (a : ℤ) (x : Vec) :
    com d W g (a • x) = sm a (com d W g x) := by
  induction g generalizing x with
  | zero => exact bcom_smul hd W a x
  | succ g ih =>
    simp only [com]
    have : vsh (len d g) (a • x) = a • vsh (len d g) x := rfl
    rw [this, ih, ih, node_sm hd]

theorem com_zero (hd : 0 < d) (W : Mat) (g : ℕ) : com d W g 0 = 0 := by
  have := com_smul hd W g 0 0
  rw [zero_smul] at this; rw [this]; funext i j; simp [sm]

theorem com_congr (hd : 0 < d) (W : Mat) (g : ℕ) (x y : Vec) (h : ∀ l < len d g, x l = y l) :
    com d W g x = com d W g y := by
  induction g generalizing x y with
  | zero => exact bcom_congr hd W x y (fun l hl => h l (by simpa [len] using hl))
  | succ g ih =>
    simp only [com]
    rw [ih x y (fun l hl => h l (by rw [len_succ]; omega)),
      ih (vsh (len d g) x) (vsh (len d g) y) (fun l hl => h _ (by rw [len_succ]; omega))]

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_open -/
section

/-! # Corollary 6.16, part 3: the opening identity (Lemma "open-id", compactification) -/

namespace PPADSIS.SubexpSIS.U6

open Finset

section
variable {d : ℕ}

theorem vst_hst_comm (r c : ℕ) (A0 A1 B0 B1 : Mat) :
    hst c (vst r A0 B0) (vst r A1 B1) = vst r (hst c A0 A1) (hst c B0 B1) := by
  funext i j; simp only [hst, vst]; split_ifs <;> rfl

theorem vst_zz (a b : ℕ) (X : Mat) : vst a 0 (vst b 0 X) = vst (a + b) 0 X := by
  funext i j; simp only [vst, Pi.zero_apply]; split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem vst_zero_left (X : Mat) : vst 0 0 X = X := by
  funext i j; simp [vst]

theorem hst_vst_zero (c r : ℕ) (X Y : Mat) : hst c (vst r 0 X) (vst r 0 Y) = vst r 0 (hst c X Y) := by
  rw [vst_hst_comm, hst_zero]

/-- Base identity, top row: `B_top (x ⊗ I_m) = BaseCom(x) V`. -/
theorem btop_zb (hd : 0 < d) (W V : Mat) (hV : Sup d (mC d) V) (x : Vec) :
    mm (lB d) (btop d W V) (zb d x) = mm d (bcom d W x) V := by
  have hm := mC_pos hd
  funext ρ c
  simp only [mm, lB_eq, sum_range_mul]
  simp only [zb, idx_mod (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) le_rfl), mul_ite, mul_zero]
  have e1 : ∀ l, ∑ k ∈ range (mC d), (if (l * mC d + k) % mC d = c then btop d W V ρ (l * mC d + k) * x ((l * mC d + k) / mC d) else 0)
      = if c < mC d then btop d W V ρ (l * mC d + c) * x l else 0 := by
    intro l
    rw [← sum_eq_at' (fun k => btop d W V ρ (l * mC d + k) * x l)]
    refine sum_congr rfl (fun k hk => ?_)
    rw [mem_range] at hk; rw [idx_mod hk, idx_div hk]
  simp only [e1]
  by_cases hc : c < mC d
  · simp only [hc, if_true]
    simp only [bcom_apply hd, btop]
    rw [show (∑ l ∈ range (L0 d), (∑ ν ∈ range d, W ρ ((l * mC d + c) / mC d * d + ν) * V ν ((l * mC d + c) % mC d)) * x l)
        = ∑ l ∈ range (L0 d), ∑ ν ∈ range d, W ρ (l * d + ν) * x l * V ν c from
      sum_congr rfl (fun l _ => by rw [idx_div hc, idx_mod hc, sum_mul]; exact sum_congr rfl (fun _ _ => by ring))]
    rw [sum_comm]
    refine sum_congr rfl (fun ν hν => ?_)
    rw [mem_range] at hν; simp only [hν, if_true, sum_mul]
  · simp only [hc, if_false, sum_const_zero]
    symm; refine sum_eq_zero (fun ν _ => ?_)
    rw [hV ν c (Or.inr (by omega))]; ring

/-- Base identity, bottom row: `B_bot (x ⊗ I_m) = −(xᵀ ⊗ I_d)`. -/
theorem bbot_zb (hd : 0 < d) (x : Vec) :
    mm (lB d) (bbot d) (zb d x) = -(tkI d (L0 d) x) := by
  have hm := mC_pos hd
  have hL := L0_pos hd
  funext ρ c
  simp only [mm, lB_eq, sum_range_mul, Pi.neg_apply]
  have e1 : ∀ l, ∑ k ∈ range (mC d), bbot d ρ (l * mC d + k) * zb d x (l * mC d + k) c
      = if c < mC d then bbot d ρ (l * mC d + c) * x l else 0 := by
    intro l
    rw [← sum_eq_at' (fun k => bbot d ρ (l * mC d + k) * x l)]
    refine sum_congr rfl (fun k hk => ?_)
    rw [mem_range] at hk; simp only [zb, idx_mod hk, idx_div hk, mul_ite, mul_zero]
    try (split_ifs <;> first | rfl | (subst_vars; rfl) | omega)
  simp only [e1]
  simp only [tkI]
  by_cases hc : c < mC d
  · have hcd : c / d < L0 d := by rw [mC_eq] at hc; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
    have key : ∀ l, l < L0 d → (l * mC d + c) / d = l * L0 d + c / d := by
      intro l _; rw [mC_eq, show l * (L0 d * d) + c = c + (l * L0 d) * d by ring,
        Nat.add_mul_div_right _ _ hd]; ring
    simp only [hc, if_true]
    have e2 : ∀ l ∈ range (L0 d), bbot d ρ (l * mC d + c) * x l =
        if l = c / d then (if c % d = ρ then -x (c / d) else 0) else 0 := by
      intro l hl; rw [mem_range] at hl
      simp only [bbot, key l hl, idx_div hcd, idx_mod hcd]
      have hmod : (l * mC d + c) % d = c % d := by
        rw [mC_eq, show l * (L0 d * d) + c = c + (l * L0 d) * d by ring, Nat.add_mul_mod_self_right]
      have hlt : l * mC d + c < L0 d * mC d := by
        calc l * mC d + c < l * mC d + mC d := by omega
          _ = (l + 1) * mC d := by ring
          _ ≤ L0 d * mC d := Nat.mul_le_mul_right _ hl
      rw [hmod, lB_eq]
      by_cases h1 : l = c / d
      · by_cases h2 : c % d = ρ
        · rw [if_pos ⟨h1, h2, hlt⟩, if_pos h1, if_pos h2, h1]; ring
        · rw [if_neg (fun h => h2 h.2.1), if_pos h1, if_neg h2]; ring
      · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
    rw [sum_congr rfl e2, sum_eq_at _ hcd]
    have hcm : c < L0 d * d := hc
    by_cases h2 : c % d = ρ <;> simp [h2, hcm]
  · simp only [hc, if_false, sum_const_zero]
    have : ¬ c < L0 d * d := hc
    simp [this]

/-- **Compactification** (Lemma "compact", one half at a time). -/
theorem compact (hd : 0 < d) (C0 C1 : Mat) (h0 : Sup d d C0) (h1 : Sup d d C1) (b : ℕ) (hb : b < 2) :
    mm (mC d) (tkI d (L0 d) (vecM d (hst d C0 C1))) (Jb d b) = if b = 0 then C0 else C1 := by
  funext ρ ν
  simp only [mm, mC_eq, sum_range_mul]
  -- k = l*d + ρ'
  have e1 : ∀ l ∈ range (L0 d), ∑ ρ' ∈ range d, tkI d (L0 d) (vecM d (hst d C0 C1)) ρ (l * d + ρ') * Jb d b (l * d + ρ') ν
      = if ρ < d then vecM d (hst d C0 C1) l * Jb d b (l * d + ρ) ν else 0 := by
    intro l hl; rw [mem_range] at hl
    rw [← sum_eq_at' (fun ρ' => vecM d (hst d C0 C1) l * Jb d b (l * d + ρ') ν)]
    refine sum_congr rfl (fun ρ' hρ' => ?_)
    rw [mem_range] at hρ'
    have hlt : l * d + ρ' < L0 d * d := by
      calc l * d + ρ' < l * d + d := by omega
        _ = (l + 1) * d := by ring
        _ ≤ L0 d * d := Nat.mul_le_mul_right _ hl
    simp only [tkI, idx_mod hρ', idx_div hρ', hlt, and_true]
    by_cases h : ρ' = ρ
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [sum_congr rfl e1]
  by_cases hρ : ρ < d
  · simp only [hρ, if_true]
    have e2 : ∀ l ∈ range (L0 d), vecM d (hst d C0 C1) l * Jb d b (l * d + ρ) ν
        = if l = (b * d + ν) * d + ρ ∧ ν < d then vecM d (hst d C0 C1) l else 0 := by
      intro l _
      simp only [Jb, idx_div hρ, idx_mod hρ]
      by_cases hν : ν < d
      · by_cases hl : l = (b * d + ν) * d + ρ
        · subst hl; simp [hν, idx_div hρ, idx_mod hρ]
        · have : ¬ (l / d = b * d + ν ∧ l % d = ρ) := by
            rintro ⟨h1, h2⟩; apply hl; rw [← h1, ← h2]; exact (Nat.div_add_mod' l d).symm
          simp [hl, this]
      · simp [hν]
    rw [sum_congr rfl e2]
    by_cases hν : ν < d
    · simp only [hν, and_true]
      have hlt : (b * d + ν) * d + ρ < L0 d := by
        unfold L0
        have : b * d + ν + 1 ≤ 2 * d := by interval_cases b <;> omega
        calc (b * d + ν) * d + ρ < (b * d + ν) * d + d := by omega
          _ = (b * d + ν + 1) * d := by ring
          _ ≤ 2 * d * d := Nat.mul_le_mul_right _ this
      rw [sum_eq_at _ hlt]
      simp only [vecM, idx_mod hρ, idx_div hρ, hst]
      interval_cases b
      · simp [hν]
      · simp only [one_mul, show ¬ (d + ν < d) by omega, if_false, show d + ν - d = ν by omega]; simp
    · simp only [hν, and_false, if_false, sum_const_zero]
      interval_cases b
      · simp [h0 ρ ν (Or.inr (by omega))]
      · simp [h1 ρ ν (Or.inr (by omega))]
  · simp only [hρ, if_false, sum_const_zero]
    interval_cases b
    · simp [h0 ρ ν (Or.inl (by omega))]
    · simp [h1 ρ ν (Or.inl (by omega))]

/-- Splitting `xᵀ ⊗ I_d` into its two halves. -/
theorem tkI_split (hd : 0 < d) (g : ℕ) (x : Vec) :
    hst (len d g * d) (tkI d (len d g) x) (tkI d (len d g) (vsh (len d g) x)) = tkI d (len d (g + 1)) x := by
  funext ρ c
  simp only [hst, tkI, len_succ, vsh]
  by_cases hc : c < len d g * d
  · simp only [hc, if_true]
    have : c < 2 * len d g * d := by nlinarith
    simp [this]
  · simp only [hc, if_false]
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + len d g * d := ⟨c - len d g * d, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd,
      show len d g + c' / d = c' / d + len d g by ring]
    have e4 : (c' < len d g * d) ↔ (c' + len d g * d < 2 * len d g * d) := by
      rw [show 2 * len d g * d = len d g * d + len d g * d by ring]; omega
    simp only [e4]

theorem com_succ (W : Mat) (g : ℕ) (x : Vec) :
    com d W (g + 1) x = bcom d W (vecM d (hst d (com d W g x) (com d W g (vsh (len d g) x)))) := rfl

theorem top_piece (hd : 0 < d) (W V : Mat) (hV : Sup d (mC d) V) (u : Vec) (b : ℕ) (X : Mat) :
    mm (lB d) (btop d W V) (mm d (mm (mC d) (zb d u) (Jb d b)) X) = mm d (bcom d W u) (mm d (Hb d V b) X) := by
  rw [← mm_assoc (lB d) d, ← mm_assoc (lB d) (mC d), btop_zb hd W V hV, mm_assoc d (mC d), mm_assoc d d]; rfl

theorem bot_piece (hd : 0 < d) (W : Mat) (hW : Sup d (mC d) W) (C0 C1 : Mat) (h0 : Sup d d C0) (h1 : Sup d d C1)
    (b : ℕ) (hb : b < 2) (X : Mat) :
    mm (lB d) (bbot d) (mm d (mm (mC d) (zb d (vecM d (hst d C0 C1))) (Jb d b)) X) =
      -(mm d (if b = 0 then C0 else C1) X) := by
  rw [← mm_assoc (lB d) d, ← mm_assoc (lB d) (mC d), bbot_zb hd, mm_neg_left, compact hd C0 C1 h0 h1 b hb, mm_neg_left]

/-- **Opening identity** (Lemma "open-id"): `B_g Z_x = [Com(x) V̄; 0; −xᵀ ⊗ I_d]`. -/
theorem open_id (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (hV : Sup d (mC d) V) (g : ℕ) (x : Vec) :
    mm ((g + 1) * lB d) (bg d W V g) (zop d W V g x) =
      vst d (mm d (com d W g x) (vbar d V g)) (vst (g * d) 0 (-(tkI d (len d g) x))) := by
  induction g generalizing x with
  | zero =>
    simp only [zero_add, one_mul, bg, zop, mm_vst, btop_zb hd W V hV, bbot_zb hd, zero_mul, vst_zero_left]
    rw [show len d 0 = L0 d by simp [len]]; rfl
  | succ g ih =>
    set u := vecM d (hst d (com d W g x) (com d W g (vsh (len d g) x))) with hu
    have hK : (g + 1 + 1) * lB d = lB d + (g + 1) * lB d := by ring
    rw [hK]
    simp only [bg, zop, ← hu, mm_vst, mm_hst_vst, mm_zero_left, add_zero]
    rw [mm_hst, top_piece hd W V hV, top_piece hd W V hV, com_succ, ← hu]
    simp only [vbar, mm_hst]
    congr 1
    rw [hu, bot_piece hd W hW _ _ (com_sup hd W hW g x) (com_sup hd W hW g _) 0 (by norm_num),
      bot_piece hd W hW _ _ (com_sup hd W hW g x) (com_sup hd W hW g _) 1 (by norm_num)]
    simp only [if_true, one_ne_zero, if_false]
    rw [ih, ih, vst_hst_comm, vst_add, hst_add]
    simp only [neg_add_cancel, hst_zero, zero_add]
    rw [hst_vst_zero, ← hst_neg, tkI_split hd, vst_zz]
    congr 1; ring

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_merge -/
section

/-! # Corollary 6.16, part 4: the verification invariant and merging (Lemmas "cert", "merge")

A layer proof is a pair of tables `T r μ ν` (the values `T_r[E_μν]`) and `L r`, with the digest
table `Q r μ ν`, derived `R r` and claimed output commitment entries `y r` (`r < d²`). The
invariant `Inv` is the pair of identities of Lemma "cert"; merging preserves it. -/

namespace PPADSIS.SubexpSIS.U6

open Finset

section
variable (d : ℕ)

/-- The elementary matrix `E_μν`. -/
def E (μ ν : ℕ) : Mat := fun i j => if i = μ ∧ j = ν then 1 else 0

/-- Linear extension of a table on elementary matrices: `F[M] = Σ M_μν F[E_μν]`. -/
def ev (F : ℕ → ℕ → Mat) (M : Mat) : Mat := ∑ μ ∈ range d, ∑ ν ∈ range d, sm (M μ ν) (F μ ν)

/-- The verification identities (Lemma "cert") at input height `g`. -/
def Inv (W V : Mat) (g : ℕ) (C : Mat) (Q T : ℕ → ℕ → ℕ → Mat) (R L : ℕ → Mat) (y : ℕ → ℤ) : Prop :=
  (∀ r < d * d, ∀ μ < d, ∀ ν < d, mm ((g + 1) * lB d) (bg d W V g) (T r μ ν) =
      vst d (mm d C (Q r μ ν)) (vst (g * d) 0 (-(mm d (E μ ν) (R r))))) ∧
  (∀ r < d * d, mm ((g + 1) * lB d) (bg d W V g) (L r) =
      vst d (mm d C (R r)) (vst (g * d) 0 (-(sm (y r) (idm d)))))

/-- The coefficients of `Node` on vectorized commitments: `vec Node(D0,D1) = N0 vec D0 + N1 vec D1`. -/
def Nc (W : Mat) (b r r' : ℕ) : ℤ := W (r % d) ((b * (d * d) + r') * d + r / d)

/-- `DMerge`: the parent digest table. -/
def dmergeQ (W V : Mat) (Q : ℕ → ℕ → ℕ → Mat) : ℕ → ℕ → ℕ → Mat := fun r μ ν =>
  ∑ b ∈ range 2, ∑ r' ∈ range (d * d),
    sm (Nc d W b r r') (mm d (Hb d V b) (ev d (Q r') (mm d (E μ ν) (Hb d V b))))

/-- `Merge`, the `T` table. -/
def mergeT (W V : Mat) (C0 C1 : Mat) (Q : ℕ → ℕ → ℕ → Mat) (T0 T1 : ℕ → ℕ → ℕ → Mat) :
    ℕ → ℕ → ℕ → Mat := fun r μ ν =>
  ∑ b ∈ range 2, ∑ r' ∈ range (d * d),
    sm (Nc d W b r r') (vst (lB d)
      (mm d (mm (mC d) (zb d (vecM d (hst d C0 C1))) (Jb d b)) (ev d (Q r') (mm d (E μ ν) (Hb d V b))))
      (ev d ((if b = 0 then T0 else T1) r') (mm d (E μ ν) (Hb d V b))))

/-- The derived `R` table of a merge. -/
def mergeR (W V : Mat) (R0 R1 : ℕ → Mat) : ℕ → Mat := fun r =>
  ∑ b ∈ range 2, ∑ r' ∈ range (d * d), sm (Nc d W b r r') (mm d (Hb d V b) ((if b = 0 then R0 else R1) r'))

/-- `Merge`, the `L` table. -/
def mergeL (W V : Mat) (C0 C1 : Mat) (R0 R1 L0' L1' : ℕ → Mat) : ℕ → Mat := fun r =>
  ∑ b ∈ range 2, ∑ r' ∈ range (d * d),
    sm (Nc d W b r r') (vst (lB d)
      (mm d (mm (mC d) (zb d (vecM d (hst d C0 C1))) (Jb d b)) ((if b = 0 then R0 else R1) r'))
      ((if b = 0 then L0' else L1') r'))

/-- The merged output entries. -/
def mergeY (W : Mat) (y0 y1 : ℕ → ℤ) : ℕ → ℤ := fun r =>
  ∑ b ∈ range 2, ∑ r' ∈ range (d * d), Nc d W b r r' * (if b = 0 then y0 else y1) r'

end

section
variable {d : ℕ}

theorem ev_congr (F G : ℕ → ℕ → Mat) (M : Mat) (h : ∀ μ < d, ∀ ν < d, F μ ν = G μ ν) :
    ev d F M = ev d G M := by
  simp only [ev]
  exact sum_congr rfl (fun μ hμ => sum_congr rfl (fun ν hν => by rw [h μ (mem_range.1 hμ) ν (mem_range.1 hν)]))

theorem ev_mm_left (k : ℕ) (A : Mat) (F : ℕ → ℕ → Mat) (M : Mat) :
    mm k A (ev d F M) = ev d (fun μ ν => mm k A (F μ ν)) M := by
  simp only [ev, mm_sum_right, mm_sm_right]

theorem ev_mm_right (k : ℕ) (B : Mat) (F : ℕ → ℕ → Mat) (M : Mat) :
    mm k (ev d F M) B = ev d (fun μ ν => mm k (F μ ν) B) M := by
  simp only [ev, mm_sum_left, mm_sm_left]

theorem ev_vst (r : ℕ) (F G : ℕ → ℕ → Mat) (M : Mat) :
    ev d (fun μ ν => vst r (F μ ν) (G μ ν)) M = vst r (ev d F M) (ev d G M) := by
  simp only [ev, vst_sm, vst_sum]

theorem ev_neg (F : ℕ → ℕ → Mat) (M : Mat) : ev d (fun μ ν => -F μ ν) M = -ev d F M := by
  simp only [ev, sm_neg, sum_neg_distrib]

theorem ev_zero (M : Mat) : ev d (fun _ _ => (0 : Mat)) M = 0 := by
  simp only [ev]; refine sum_eq_zero (fun _ _ => sum_eq_zero (fun _ _ => ?_)); funext i j; simp [sm]

theorem ev_E (M : Mat) (hM : Sup d d M) : ev d (E) M = M := by
  funext i j
  simp only [ev, Finset.sum_apply, sm, E]
  by_cases hi : i < d
  · by_cases hj : j < d
    · rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (mem_range.2 hj) h
      · intro b _ hb; refine sum_eq_zero (fun c _ => ?_); simp [Ne.symm hb]
      · intro h; exact absurd (mem_range.2 hi) h
    · rw [hM i j (Or.inr (by omega))]
      refine sum_eq_zero (fun μ _ => sum_eq_zero (fun ν hν => ?_))
      rw [mem_range] at hν; have : j ≠ ν := by omega
      simp [this]
  · rw [hM i j (Or.inl (by omega))]
    refine sum_eq_zero (fun μ hμ => sum_eq_zero (fun ν _ => ?_))
    rw [mem_range] at hμ; have : i ≠ μ := by omega
    simp [this]

theorem mm_sup (k r c : ℕ) (A B : Mat) (hA : ∀ i j, r ≤ i → A i j = 0) (hB : ∀ i j, c ≤ j → B i j = 0) :
    Sup r c (mm k A B) := by
  intro i j h; simp only [mm]
  refine sum_eq_zero (fun l _ => ?_)
  rcases h with h | h
  · rw [hA i l h]; ring
  · rw [hB l j h]; ring

theorem E_sup (μ ν : ℕ) (hμ : μ < d) (hν : ν < d) : Sup d d (E μ ν) := by
  intro i j h; simp only [E]; rw [if_neg]; omega

theorem Jb_col (b k ν : ℕ) (h : d ≤ ν) : Jb d b k ν = 0 := by
  simp only [Jb]; rw [if_neg]; omega

theorem Hb_sup (V : Mat) (hV : Sup d (mC d) V) (b : ℕ) : Sup d d (Hb d V b) :=
  mm_sup _ _ _ _ _ (fun i j h => hV i j (Or.inl h)) (fun i j h => Jb_col b i j h)

/-- `B_{g+1}` applied to a matrix stacked as `[Top; Bot]` with `Top` of `ℓB` rows. -/
theorem bg_succ_mul (W V : Mat) (g : ℕ) (Top Bot : Mat) :
    mm ((g + 1 + 1) * lB d) (bg d W V (g + 1)) (vst (lB d) Top Bot) =
      vst d (mm (lB d) (btop d W V) Top)
        (vst d (mm (lB d) (bbot d) Top) 0 + mm ((g + 1) * lB d) (bg d W V g) Bot) := by
  rw [show (g + 1 + 1) * lB d = lB d + (g + 1) * lB d by ring]
  simp only [bg, mm_vst, mm_hst_vst, mm_zero_left, add_zero]

/-- One summand of the merged `T` table satisfies the parent identity. -/
theorem merge_piece (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (hV : Sup d (mC d) V) (g : ℕ)
    (C0 C1 : Mat) (h0 : Sup d d C0) (h1 : Sup d d C1) (b : ℕ) (hb : b < 2)
    (Qr : ℕ → ℕ → Mat) (Tb : ℕ → ℕ → Mat) (Rb : Mat)
    (hT : ∀ μ < d, ∀ ν < d, mm ((g + 1) * lB d) (bg d W V g) (Tb μ ν) =
      vst d (mm d (if b = 0 then C0 else C1) (Qr μ ν)) (vst (g * d) 0 (-(mm d (E μ ν) Rb))))
    (M : Mat) (hM : Sup d d M) :
    mm ((g + 1 + 1) * lB d) (bg d W V (g + 1))
      (vst (lB d) (mm d (mm (mC d) (zb d (vecM d (hst d C0 C1))) (Jb d b)) (ev d Qr M)) (ev d Tb M)) =
      vst d (mm d (node d W C0 C1) (mm d (Hb d V b) (ev d Qr M)))
        (vst ((g + 1) * d) 0 (-(mm d M Rb))) := by
  rw [bg_succ_mul, top_piece hd W V hV, bot_piece hd W hW C0 C1 h0 h1 b hb, ev_mm_left ((g + 1) * lB d) (bg d W V g)]
  rw [ev_congr _ _ M hT]
  rw [ev_vst, ev_vst, ev_neg, ← ev_mm_left, ← ev_mm_right, ev_E M hM]
  have hz : ev d (fun _ _ => (0 : Mat)) M = 0 := ev_zero M
  simp only [hz]
  rw [vst_add, neg_add_cancel, zero_add, vst_zz]
  congr 2; ring

theorem merge_piece_L (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (hV : Sup d (mC d) V) (g : ℕ)
    (C0 C1 : Mat) (h0 : Sup d d C0) (h1 : Sup d d C1) (b : ℕ) (hb : b < 2) (Rb Lb : Mat) (yb : ℤ)
    (hL : mm ((g + 1) * lB d) (bg d W V g) Lb =
      vst d (mm d (if b = 0 then C0 else C1) Rb) (vst (g * d) 0 (-(sm yb (idm d))))) :
    mm ((g + 1 + 1) * lB d) (bg d W V (g + 1))
      (vst (lB d) (mm d (mm (mC d) (zb d (vecM d (hst d C0 C1))) (Jb d b)) Rb) Lb) =
      vst d (mm d (node d W C0 C1) (mm d (Hb d V b) Rb)) (vst ((g + 1) * d) 0 (-(sm yb (idm d)))) := by
  rw [bg_succ_mul, top_piece hd W V hV, bot_piece hd W hW C0 C1 h0 h1 b hb, hL]
  rw [vst_add, neg_add_cancel, zero_add, vst_zz]
  congr 2; ring

theorem collect {ι κ : Type*} (s : Finset ι) (t : Finset κ) (c : ι → κ → ℤ) (k : ℕ) (X Y : ι → κ → Mat) :
    ∑ b ∈ s, ∑ r ∈ t, sm (c b r) (vst d (X b r) (vst k 0 (-(Y b r)))) =
      vst d (∑ b ∈ s, ∑ r ∈ t, sm (c b r) (X b r)) (vst k 0 (-(∑ b ∈ s, ∑ r ∈ t, sm (c b r) (Y b r)))) := by
  funext i j
  simp only [Finset.sum_apply, vst, sm, Pi.neg_apply, Pi.zero_apply]
  by_cases hi : i < d
  · simp [hi]
  · simp only [hi, if_false]
    by_cases hk : i - d < k
    · simp [hk]
    · simp only [hk, if_false, mul_neg, sum_neg_distrib, mul_sum]

/-- **Merging preserves the verification identities** (Lemmas "cert" and "merge"). -/
theorem merge_inv (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (hV : Sup d (mC d) V) (g : ℕ)
    (C0 C1 : Mat) (h0 : Sup d d C0) (h1 : Sup d d C1) (Q T0 T1 : ℕ → ℕ → ℕ → Mat)
    (R0 R1 L0' L1' : ℕ → Mat) (y0 y1 : ℕ → ℤ)
    (i0 : Inv d W V g C0 Q T0 R0 L0' y0) (i1 : Inv d W V g C1 Q T1 R1 L1' y1) :
    Inv d W V (g + 1) (node d W C0 C1) (dmergeQ d W V Q) (mergeT d W V C0 C1 Q T0 T1)
      (mergeR d W V R0 R1) (mergeL d W V C0 C1 R0 R1 L0' L1') (mergeY d W y0 y1) := by
  have hM : ∀ μ < d, ∀ ν < d, ∀ b, Sup d d (mm d (E μ ν) (Hb d V b)) := fun μ hμ ν hν b =>
    mm_sup _ _ _ _ _ (fun i j h => E_sup μ ν hμ hν i j (Or.inl h)) (fun i j h => Hb_sup V hV b i j (Or.inr h))
  constructor
  · intro r _ μ hμ ν hν
    simp only [mergeT, mm_sum_right, mm_sm_right]
    have e : ∀ b ∈ range 2, ∀ r' ∈ range (d * d),
        sm (Nc d W b r r') (mm ((g + 1 + 1) * lB d) (bg d W V (g + 1)) (vst (lB d)
          (mm d (mm (mC d) (zb d (vecM d (hst d C0 C1))) (Jb d b)) (ev d (Q r') (mm d (E μ ν) (Hb d V b))))
          (ev d ((if b = 0 then T0 else T1) r') (mm d (E μ ν) (Hb d V b))))) =
        sm (Nc d W b r r') (vst d (mm d (node d W C0 C1) (mm d (Hb d V b) (ev d (Q r') (mm d (E μ ν) (Hb d V b)))))
          (vst ((g + 1) * d) 0 (-(mm d (mm d (E μ ν) (Hb d V b)) ((if b = 0 then R0 else R1) r'))))) := by
      intro b hb r' hr'
      rw [mem_range] at hb hr'
      congr 1
      refine merge_piece hd W V hW hV g C0 C1 h0 h1 b hb (Q r') _ _ ?_ _ (hM μ hμ ν hν b)
      intro μ' hμ' ν' hν'
      interval_cases b
      · simpa using i0.1 r' hr' μ' hμ' ν' hν'
      · simpa using i1.1 r' hr' μ' hμ' ν' hν'
    rw [sum_congr rfl (fun b hb => sum_congr rfl (e b hb)), collect]
    simp only [dmergeQ, mergeR, mm_sum_right, mm_sm_right, mm_assoc]
  · intro r _
    simp only [mergeL, mm_sum_right, mm_sm_right]
    have e : ∀ b ∈ range 2, ∀ r' ∈ range (d * d),
        sm (Nc d W b r r') (mm ((g + 1 + 1) * lB d) (bg d W V (g + 1)) (vst (lB d)
          (mm d (mm (mC d) (zb d (vecM d (hst d C0 C1))) (Jb d b)) ((if b = 0 then R0 else R1) r'))
          ((if b = 0 then L0' else L1') r'))) =
        sm (Nc d W b r r') (vst d (mm d (node d W C0 C1) (mm d (Hb d V b) ((if b = 0 then R0 else R1) r')))
          (vst ((g + 1) * d) 0 (-(sm ((if b = 0 then y0 else y1) r') (idm d))))) := by
      intro b hb r' hr'
      rw [mem_range] at hb hr'
      congr 1
      refine merge_piece_L hd W V hW hV g C0 C1 h0 h1 b hb _ _ _ ?_
      interval_cases b
      · simpa using i0.2 r' hr'
      · simpa using i1.2 r' hr'
    rw [sum_congr rfl (fun b hb => sum_congr rfl (e b hb)), collect]
    simp only [mergeR, mergeY, mm_sum_right, mm_sm_right]
    congr 3
    funext i j
    simp only [Finset.sum_apply, sm, sum_mul, mul_assoc]

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_base -/
section

/-! # Corollary 6.16, part 5: base layer proofs and output commitments

A layer is a list of `K` terms `τ k = (i, j, o, s)`: output coordinate `o` gets `s·x_i·x_j`. -/

namespace PPADSIS.SubexpSIS.U6

open Finset

abbrev Term := ℕ × ℕ × ℕ × ℤ

section
variable (d : ℕ)

/-- The `i`-th block of `d` columns. -/
def cb (A : Mat) (i : ℕ) : Mat := fun r c => if c < d then A r (i * d + c) else 0

/-- The unit vector `e_o`. -/
def unit (o : ℕ) : Vec := fun l => if l = o then 1 else 0

/-- Output weights `w_{o,r}`: the vectorized commitment to `e_o`. -/
def wt (W : Mat) (o r : ℕ) : ℤ := vecM d (bcom d W (unit o)) r

/-- The output of one copy of the layer. -/
def lout (τ : ℕ → Term) (K : ℕ) (x : Vec) : Vec :=
  ∑ k ∈ range K, ((τ k).2.2.2 * x (τ k).1 * x (τ k).2.1) • unit (τ k).2.2.1

def baseQ (W V : Mat) (a : ℕ) (τ : ℕ → Term) (K : ℕ) : ℕ → ℕ → ℕ → Mat := fun r μ ν =>
  ∑ k ∈ range K, sm ((τ k).2.2.2 * wt d W (τ k).2.2.1 r)
    (mm d (mm d (cb d (vbar d V a) (τ k).1) (E μ ν)) (cb d (vbar d V a) (τ k).2.1))

def baseT (W V : Mat) (a : ℕ) (τ : ℕ → Term) (K : ℕ) (x : Vec) : ℕ → ℕ → ℕ → Mat := fun r μ ν =>
  ∑ k ∈ range K, sm ((τ k).2.2.2 * wt d W (τ k).2.2.1 r)
    (mm d (mm d (cb d (zop d W V a x) (τ k).1) (E μ ν)) (cb d (vbar d V a) (τ k).2.1))

def baseR (W V : Mat) (a : ℕ) (τ : ℕ → Term) (K : ℕ) (x : Vec) : ℕ → Mat := fun r =>
  ∑ k ∈ range K, sm ((τ k).2.2.2 * wt d W (τ k).2.2.1 r * x (τ k).1) (cb d (vbar d V a) (τ k).2.1)

def baseL (W V : Mat) (a : ℕ) (τ : ℕ → Term) (K : ℕ) (x : Vec) : ℕ → Mat := fun r =>
  ∑ k ∈ range K, sm ((τ k).2.2.2 * wt d W (τ k).2.2.1 r * x (τ k).1) (cb d (zop d W V a x) (τ k).2.1)

def baseY (W : Mat) (τ : ℕ → Term) (K : ℕ) (x : Vec) : ℕ → ℤ := fun r =>
  ∑ k ∈ range K, (τ k).2.2.2 * wt d W (τ k).2.2.1 r * x (τ k).1 * x (τ k).2.1

/-- Un-vectorize `d²` entries into a `d × d` matrix (the output commitment of `OutCom`). -/
def unvec (y : ℕ → ℤ) : Mat := fun ρ ν => if ρ < d ∧ ν < d then y (ν * d + ρ) else 0

end

section
variable {d : ℕ}

theorem mm_cb (k : ℕ) (A B : Mat) (i : ℕ) : mm k A (cb d B i) = cb d (mm k A B) i := by
  funext r c; simp only [mm, cb]; split_ifs <;> simp

theorem cb_vst (r : ℕ) (A B : Mat) (i : ℕ) : cb d (vst r A B) i = vst r (cb d A i) (cb d B i) := by
  funext p c; simp only [cb, vst]; split_ifs <;> rfl

theorem cb_neg (A : Mat) (i : ℕ) : cb d (-A) i = -cb d A i := by
  funext p c; simp only [cb, Pi.neg_apply]; split_ifs <;> simp

theorem cb_zero (i : ℕ) : cb d (0 : Mat) i = 0 := by
  funext p c; simp only [cb, Pi.zero_apply]; split_ifs <;> rfl

theorem cb_tkI (hd : 0 < d) (ℓ : ℕ) (x : Vec) (i : ℕ) (hi : i < ℓ) : cb d (tkI d ℓ x) i = sm (x i) (idm d) := by
  funext ρ c; simp only [cb, tkI, sm, idm]
  by_cases hc : c < d
  · have h1 : i * d + c < ℓ * d := by
      calc i * d + c < i * d + d := by omega
        _ = (i + 1) * d := by ring
        _ ≤ ℓ * d := Nat.mul_le_mul_right _ hi
    rw [if_pos hc, idx_mod hc, idx_div hc]
    by_cases h : c = ρ
    · subst h; simp [h1, hc]
    · simp [h, Ne.symm h]
  · rw [if_neg hc]; simp only [mul_ite, mul_one, mul_zero]; rw [if_neg (by omega)]

/-- Blockwise opening identity: `B_g Z_i(x) = [Com(x) V_i; 0; −x_i I_d]`. -/
theorem open_blk (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (hV : Sup d (mC d) V) (g : ℕ) (x : Vec)
    (i : ℕ) (hi : i < len d g) :
    mm ((g + 1) * lB d) (bg d W V g) (cb d (zop d W V g x) i) =
      vst d (mm d (com d W g x) (cb d (vbar d V g) i)) (vst (g * d) 0 (-(sm (x i) (idm d)))) := by
  rw [mm_cb, open_id hd W V hW hV, cb_vst, cb_vst, cb_neg, cb_tkI hd _ x i hi, cb_zero, mm_cb]

theorem collect1 {ι : Type*} (s : Finset ι) (c : ι → ℤ) (k : ℕ) (X Y : ι → Mat) :
    ∑ b ∈ s, sm (c b) (vst d (X b) (vst k 0 (-(Y b)))) =
      vst d (∑ b ∈ s, sm (c b) (X b)) (vst k 0 (-(∑ b ∈ s, sm (c b) (Y b)))) := by
  funext i j
  simp only [Finset.sum_apply, vst, sm, Pi.neg_apply, Pi.zero_apply]
  by_cases hi : i < d
  · simp [hi]
  · simp only [hi, if_false]
    by_cases hk : i - d < k
    · simp [hk]
    · simp only [hk, if_false, mul_neg, sum_neg_distrib]

theorem sm_idm_mm (a : ℤ) (A : Mat) (hA : ∀ i j, d ≤ i → A i j = 0) : mm d (sm a (idm d)) A = sm a A := by
  rw [mm_sm_left, mm_idm_left d A hA]

/-- **Base layer proofs satisfy the verification identities** (Lemma "cert", one copy). -/
theorem base_inv (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (hV : Sup d (mC d) V) (a : ℕ)
    (τ : ℕ → Term) (K : ℕ) (hτ : ∀ k < K, (τ k).1 < len d a ∧ (τ k).2.1 < len d a) (x : Vec) :
    Inv d W V a (com d W a x) (baseQ d W V a τ K) (baseT d W V a τ K x) (baseR d W V a τ K x)
      (baseL d W V a τ K x) (baseY d W τ K x) := by
  constructor
  · intro r _ μ hμ ν hν
    simp only [baseT, mm_sum_right, mm_sm_right]
    have e : ∀ k ∈ range K, sm ((τ k).2.2.2 * wt d W (τ k).2.2.1 r)
        (mm ((a + 1) * lB d) (bg d W V a) (mm d (mm d (cb d (zop d W V a x) (τ k).1) (E μ ν)) (cb d (vbar d V a) (τ k).2.1))) =
        sm ((τ k).2.2.2 * wt d W (τ k).2.2.1 r)
          (vst d (mm d (com d W a x) (mm d (mm d (cb d (vbar d V a) (τ k).1) (E μ ν)) (cb d (vbar d V a) (τ k).2.1)))
            (vst (a * d) 0 (-(mm d (E μ ν) (sm (x (τ k).1) (cb d (vbar d V a) (τ k).2.1)))))) := by
      intro k hk; rw [mem_range] at hk
      congr 1
      rw [← mm_assoc, ← mm_assoc, open_blk hd W V hW hV a x _ (hτ k hk).1, mm_vst, mm_vst, mm_vst, mm_vst,
        mm_zero_left, mm_zero_left, mm_neg_left, mm_neg_left, mm_assoc, mm_assoc, sm_idm_mm _ _ (fun i j h => E_sup μ ν hμ hν i j (Or.inl h)),
        mm_sm_right, mm_sm_left, mm_assoc d d (cb d (vbar d V a) (τ k).1)]
    rw [sum_congr rfl e, collect1]
    simp only [baseQ, baseR, mm_sum_right, mm_sm_right, mm_sm_left]
    congr 3
    refine sum_congr rfl (fun k _ => ?_)
    funext i j; simp only [sm]; ring
  · intro r _
    simp only [baseL, mm_sum_right, mm_sm_right]
    have e : ∀ k ∈ range K, sm ((τ k).2.2.2 * wt d W (τ k).2.2.1 r * x (τ k).1)
        (mm ((a + 1) * lB d) (bg d W V a) (cb d (zop d W V a x) (τ k).2.1)) =
        sm ((τ k).2.2.2 * wt d W (τ k).2.2.1 r * x (τ k).1)
          (vst d (mm d (com d W a x) (cb d (vbar d V a) (τ k).2.1)) (vst (a * d) 0 (-(sm (x (τ k).2.1) (idm d))))) := by
      intro k hk; rw [mem_range] at hk
      rw [open_blk hd W V hW hV a x _ (hτ k hk).2]
    rw [sum_congr rfl e, collect1]
    simp only [baseR, baseY, mm_sum_right, mm_sm_right]
    congr 3
    funext i j; simp only [Finset.sum_apply, sm, sum_mul]
    refine sum_congr rfl (fun k _ => by ring)

theorem bcom_sum (hd : 0 < d) (W : Mat) {ι : Type*} (s : Finset ι) (c : ι → ℤ) (v : ι → Vec) :
    bcom d W (∑ k ∈ s, c k • v k) = ∑ k ∈ s, sm (c k) (bcom d W (v k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bcom_zero hd]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, bcom_add hd, bcom_smul hd, ih]

theorem vecM_sum {ι : Type*} (s : Finset ι) (A : ι → Mat) (k : ℕ) :
    vecM d (∑ i ∈ s, A i) k = ∑ i ∈ s, vecM d (A i) k := by
  simp [vecM, Finset.sum_apply]

/-- The base claimed output is the vectorized commitment to the layer's output. -/
theorem baseY_eq (hd : 0 < d) (W : Mat) (τ : ℕ → Term) (K : ℕ) (x : Vec) (r : ℕ) :
    baseY d W τ K x r = vecM d (bcom d W (lout τ K x)) r := by
  rw [lout, bcom_sum hd, vecM_sum]
  refine sum_congr rfl (fun k _ => ?_)
  simp only [vecM, sm, wt]; ring

theorem unvec_vecM (C : Mat) (hC : Sup d d C) : unvec d (vecM d C) = C := by
  funext ρ ν; simp only [unvec, vecM]
  split_ifs with h
  · rw [idx_mod h.1, idx_div h.1]
  · rw [hC]; by_contra h'; push_neg at h'; omega

theorem vecM_unvec (y : ℕ → ℤ) (r : ℕ) (hr : r < d * d) : vecM d (unvec d y) r = y r := by
  have hd : 0 < d := by rcases Nat.eq_zero_or_pos d with h | h <;> simp_all
  simp only [vecM, unvec]
  have h1 : r % d < d := Nat.mod_lt _ hd
  have h2 : r / d < d := Nat.div_lt_of_lt_mul hr
  rw [if_pos ⟨h1, h2⟩, Nat.div_add_mod' r d]

/-- The merged claimed output is the vectorized `Node` of the children's output commitments. -/
theorem mergeY_eq (hd : 0 < d) (W : Mat) (y0 y1 : ℕ → ℤ) (r : ℕ) (hr : r < d * d) :
    mergeY d W y0 y1 r = vecM d (node d W (unvec d y0) (unvec d y1)) r := by
  have h2 : r / d < d := Nat.div_lt_of_lt_mul hr
  simp only [mergeY, vecM, node, bcom_apply hd, h2, if_true]
  rw [show L0 d = 2 * (d * d) by unfold L0; ring, sum_range_mul]
  refine sum_congr rfl (fun b hb => sum_congr rfl (fun r' hr' => ?_))
  rw [mem_range] at hb hr'
  have hr'd : r' / d < d := Nat.div_lt_of_lt_mul hr'
  have hm : r' % d < d := Nat.mod_lt _ hd
  interval_cases b
  · have e1 : (0 * (d * d) + r') % d = r' % d := by simp
    have e2 : (0 * (d * d) + r') / d = r' / d := by simp
    simp only [Nc, hst, unvec, e1, e2, hr'd, hm, and_self, if_true, Nat.div_add_mod' r' d]
  · have e1 : (1 * (d * d) + r') % d = r' % d := by
      rw [show 1 * (d * d) + r' = r' + d * d by ring, Nat.add_mul_mod_self_right]
    have e2 : (1 * (d * d) + r') / d = d + r' / d := by
      rw [show 1 * (d * d) + r' = r' + d * d by ring, Nat.add_mul_div_right _ _ hd]; ring
    simp only [Nc, hst, unvec, e1, e2, Nat.not_lt.mpr (Nat.le_add_right d (r' / d)), if_false,
      Nat.add_sub_cancel_left, hm, hr'd, and_self, if_true, Nat.div_add_mod' r' d, one_ne_zero]

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_uniq -/
section

/-! # Corollary 6.16, part 6: acceptance and uniqueness of layer proofs (Lemmas "bidiag",
"cert-unique", "tree") -/

namespace PPADSIS.SubexpSIS.U6

open Finset

section
variable (d : ℕ)

/-- A short nonzero integer kernel vector of `W` or of `V` (entries bounded by `m·B`). -/
def Kern (W V : Mat) (B : ℕ) : Prop :=
  ∃ w : Vec, (∃ k < mC d, w k ≠ 0) ∧ (∀ k, mC d ≤ k → w k = 0) ∧ (∀ k, |w k| ≤ (mC d * B : ℕ)) ∧
    ((∀ ρ < d, ∑ k ∈ range (mC d), W ρ k * w k = 0) ∨ (∀ ρ < d, ∑ k ∈ range (mC d), V ρ k * w k = 0))

/-- `V` is binary. -/
def Bin (V : Mat) : Prop := ∀ i j, V i j = 0 ∨ V i j = 1

/-- The derived `R` table: minus the last block row of `B_g T_r[I]`. -/
def derR (W V : Mat) (g : ℕ) (T : ℕ → ℕ → ℕ → Mat) (r : ℕ) : Mat := fun i j =>
  if i < d ∧ j < d then -(mm ((g + 1) * lB d) (bg d W V g) (∑ μ ∈ range d, T r μ μ) ((g + 1) * d + i) j) else 0

/-- The derived output entry: minus the corner of the last block row of `B_g L_r`. -/
def derY (W V : Mat) (g : ℕ) (L : ℕ → Mat) (r : ℕ) : ℤ :=
  -(mm ((g + 1) * lB d) (bg d W V g) (L r) ((g + 1) * d) 0)

/-- **Acceptance** of a layer proof `(T, L)` for input commitment `C` and digest `Q` at input height
`g` (checks 2–4 of `PVer`): the identities of Lemma "cert" with the derived `R` and `y`, on all
rows and the first `d` columns. -/
def Acc (W V : Mat) (g : ℕ) (C : Mat) (Q T : ℕ → ℕ → ℕ → Mat) (L : ℕ → Mat) : Prop :=
  ∀ r < d * d,
    (∀ μ < d, ∀ ν < d, ∀ i < (g + 2) * d, ∀ j < d,
      mm ((g + 1) * lB d) (bg d W V g) (T r μ ν) i j =
        vst d (mm d C (Q r μ ν)) (vst (g * d) 0 (-(mm d (E μ ν) (derR d W V g T r)))) i j) ∧
    (∀ i < (g + 2) * d, ∀ j < d,
      mm ((g + 1) * lB d) (bg d W V g) (L r) i j =
        vst d (mm d C (derR d W V g T r)) (vst (g * d) 0 (-(sm (derY d W V g L r) (idm d)))) i j)

end

section
variable {d : ℕ}

theorem vst_last (g : ℕ) (X Y : Mat) (i j : ℕ) (hi : i < d) :
    vst d X (vst (g * d) 0 Y) ((g + 1) * d + i) j = Y i j := by
  simp only [vst]
  rw [show (g + 1) * d + i = d + (g * d + i) by ring, if_neg (by omega), Nat.add_sub_cancel_left,
    if_neg (by omega), Nat.add_sub_cancel_left]

/-- Completeness of verification: the identities give acceptance, with the honest `R`, `y`. -/
theorem inv_derR (hd : 0 < d) (W V : Mat) (g : ℕ) (C : Mat) (Q T : ℕ → ℕ → ℕ → Mat) (R L : ℕ → Mat)
    (y : ℕ → ℤ) (hI : Inv d W V g C Q T R L y) (hR : ∀ r, Sup d d (R r)) (r : ℕ) (hr : r < d * d) :
    derR d W V g T r = R r := by
  funext i j
  simp only [derR]
  split_ifs with h
  · rw [mm_sum_right, Finset.sum_apply, Finset.sum_apply]
    rw [sum_congr rfl (fun μ hμ => by rw [hI.1 r hr μ (mem_range.1 hμ) μ (mem_range.1 hμ), vst_last g _ _ i j h.1])]
    simp only [Pi.neg_apply, sum_neg_distrib, neg_neg]
    rw [← Finset.sum_apply, ← Finset.sum_apply, ← mm_sum_left]
    have : ∑ μ ∈ range d, E μ μ = idm d := by
      funext a b; simp only [Finset.sum_apply, E, idm]
      by_cases hab : a = b ∧ a < d
      · obtain ⟨rfl, ha⟩ := hab
        rw [sum_eq_single a]
        · simp [ha]
        · intro b _ hb; rw [if_neg]; rintro ⟨h1, -⟩; exact hb h1.symm
        · intro h; exact absurd (mem_range.2 ha) h
      · rw [if_neg hab]; refine sum_eq_zero (fun μ hμ => ?_); rw [mem_range] at hμ
        rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hab ⟨rfl, hμ⟩
    rw [this, mm_idm_left d _ (fun a b h => hR r a b (Or.inl h))]
  · rw [hR r i j (by omega)]

theorem inv_derY (hd : 0 < d) (W V : Mat) (g : ℕ) (C : Mat) (Q T : ℕ → ℕ → ℕ → Mat) (R L : ℕ → Mat)
    (y : ℕ → ℤ) (hI : Inv d W V g C Q T R L y) (r : ℕ) (hr : r < d * d) :
    derY d W V g L r = y r := by
  simp only [derY]
  have := vst_last (d := d) g (mm d C (R r)) (-(sm (y r) (idm d))) 0 0 hd
  rw [add_zero] at this
  rw [hI.2 r hr, this]; simp [sm, idm, hd]

theorem inv_acc (hd : 0 < d) (W V : Mat) (g : ℕ) (C : Mat) (Q T : ℕ → ℕ → ℕ → Mat) (R L : ℕ → Mat)
    (y : ℕ → ℤ) (hI : Inv d W V g C Q T R L y) (hR : ∀ r, Sup d d (R r)) : Acc d W V g C Q T L := by
  intro r hr
  rw [inv_derR hd W V g C Q T R L y hI hR r hr, inv_derY hd W V g C Q T R L y hI r hr]
  exact ⟨fun μ hμ ν hν i _ j _ => by rw [hI.1 r hr μ hμ ν hν], fun i _ j _ => by rw [hI.2 r hr]⟩

/-! ### Extraction of kernel vectors -/

theorem abs_sum_bin (V : Mat) (hV : Bin V) (n : ℕ) (v : ℕ → ℤ) (B : ℕ) (hv : ∀ k, |v k| ≤ B) (ρ : ℕ) :
    |∑ k ∈ range n, V ρ k * v k| ≤ (n * B : ℕ) := by
  calc |∑ k ∈ range n, V ρ k * v k| ≤ ∑ k ∈ range n, |V ρ k * v k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range n, (B : ℤ) := by
      refine sum_le_sum (fun k _ => ?_)
      rw [abs_mul]; rcases hV ρ k with h | h <;> rw [h] <;> simp [hv k]
    _ = ((n * B : ℕ) : ℤ) := by simp

/-- From `B_top v = 0` with `v ≠ 0` (Lemma "bidiag", the two cases). -/
theorem kern_of_btop (hd : 0 < d) (W V : Mat) (hV : Bin V) (B : ℕ) (v : Vec)
    (hne : ∃ c < lB d, v c ≠ 0) (hB : ∀ c, |v c| ≤ B)
    (h0 : ∀ ρ < d, ∑ c ∈ range (lB d), btop d W V ρ c * v c = 0) : Kern d W V B := by
  have hm := mC_pos hd
  -- w' = (I ⊗ V) v
  set w' : Vec := fun k => if k < mC d then ∑ k' ∈ range (mC d), V (k % d) k' * v ((k / d) * mC d + k') else 0 with hw'
  have e : ∀ ρ, ∑ c ∈ range (lB d), btop d W V ρ c * v c = ∑ k ∈ range (mC d), W ρ k * w' k := by
    intro ρ
    rw [lB_eq, sum_range_mul]
    conv_rhs => rw [mC_eq, sum_range_mul]
    refine sum_congr rfl (fun l hl => ?_)
    rw [mem_range] at hl
    simp only [btop, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl (fun ν hν => ?_)
    rw [mem_range] at hν
    have hlt : l * d + ν < mC d := by
      calc l * d + ν < l * d + d := by omega
        _ = (l + 1) * d := by ring
        _ ≤ L0 d * d := Nat.mul_le_mul_right _ hl
    simp only [hw', hlt, if_true, idx_mod hν, idx_div hν, mul_sum]
    refine sum_congr rfl (fun k' hk' => ?_)
    rw [mem_range] at hk'
    rw [idx_div hk', idx_mod hk']; ring
  have hW' : ∀ ρ < d, ∑ k ∈ range (mC d), W ρ k * w' k = 0 := fun ρ hρ => by rw [← e, h0 ρ hρ]
  by_cases hz : ∃ k < mC d, w' k ≠ 0
  · refine ⟨w', hz, fun k hk => by simp [hw', show ¬ k < mC d by omega], fun k => ?_, Or.inl hW'⟩
    simp only [hw']; split_ifs
    · exact abs_sum_bin V hV _ _ B (fun k' => hB _) _
    · simp; positivity
  · push_neg at hz
    obtain ⟨c, hc, hvc⟩ := hne
    -- the block `l = c / m` of `v` is a kernel vector of `V`
    set l := c / mC d
    have hl : l < L0 d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
    refine ⟨fun k => if k < mC d then v (l * mC d + k) else 0, ⟨c % mC d, Nat.mod_lt _ hm, ?_⟩,
      fun k hk => by simp [show ¬ k < mC d by omega], fun k => ?_, Or.inr ?_⟩
    · simp only [Nat.mod_lt _ hm, if_true]; rwa [Nat.div_add_mod']
    · dsimp only; split_ifs
      · calc |v (l * mC d + k)| ≤ B := hB _
          _ ≤ ((mC d * B : ℕ) : ℤ) := by push_cast; nlinarith [abs_nonneg (v 0)]
      · simp; positivity
    · intro ρ hρ
      have := hz (l * d + ρ) (by
        calc l * d + ρ < l * d + d := by omega
          _ = (l + 1) * d := by ring
          _ ≤ L0 d * d := Nat.mul_le_mul_right _ hl)
      simp only [hw', show l * d + ρ < mC d by
        calc l * d + ρ < l * d + d := by omega
          _ = (l + 1) * d := by ring
          _ ≤ L0 d * d := Nat.mul_le_mul_right _ hl, if_true, idx_mod hρ, idx_div hρ] at this
      refine (sum_congr rfl (fun k hk => ?_)).trans this
      simp only [mem_range.1 hk, if_true]

theorem col_btop (B : ℕ) (W V D : Mat) (j : ℕ) (hj : j < d) (hne : ∃ c < lB d, D c j ≠ 0) (hB : ∀ i j, |D i j| ≤ B)
    (h0 : ∀ ρ < d, mm (lB d) (btop d W V) D ρ j = 0) (hd : 0 < d) (hV : Bin V) : Kern d W V B :=
  kern_of_btop hd W V hV B (fun c => D c j) hne (fun c => hB c j) h0

/-- **Bidiagonal kernels** (Lemma "bidiag"). -/
theorem bidiag (hd : 0 < d) (W V : Mat) (hV : Bin V) (B : ℕ) :
    ∀ (g : ℕ) (D : Mat), (∀ i j, |D i j| ≤ B) → Sup ((g + 1) * lB d) d D → (∃ i j, D i j ≠ 0) →
      (∀ i < (g + 1) * d, ∀ j < d, mm ((g + 1) * lB d) (bg d W V g) D i j = 0) → Kern d W V B := by
  intro g
  induction g with
  | zero =>
    intro D hB hS hne h0
    obtain ⟨i, j, hij⟩ := hne
    have hi : i < lB d := by by_contra h; exact hij (hS i j (Or.inl (by simpa using h)))
    have hj : j < d := by by_contra h; exact hij (hS i j (Or.inr (by omega)))
    refine col_btop B W V D j hj ⟨i, hi, hij⟩ hB (fun ρ hρ => ?_) hd hV
    have := h0 ρ (by simpa using hρ) j hj
    simpa [bg, mm_vst, vst, hρ] using this
  | succ g ih =>
    intro D hB hS hne h0
    set Dt : Mat := fun i j => if i < lB d then D i j else 0 with hDt
    set Dr : Mat := rshift (lB d) D with hDr
    have hD : D = vst (lB d) Dt Dr := by
      funext i j; simp only [vst, hDt, hDr, rshift]; split_ifs with h
      · rfl
      · congr 1; omega
    have hprod := bg_succ_mul (d := d) W V g Dt Dr
    rw [← hD] at hprod
    by_cases ht : ∃ i j, Dt i j ≠ 0
    · obtain ⟨i, j, hij⟩ := ht
      have hi : i < lB d := by by_contra h; simp [hDt, h] at hij
      have hj : j < d := by
        by_contra h; apply hij; simp only [hDt]; split_ifs
        · exact hS i j (Or.inr (by omega))
        all_goals rfl
      refine col_btop B W V Dt j hj ⟨i, hi, hij⟩ (fun a b => ?_) (fun ρ hρ => ?_) hd hV
      · simp only [hDt]; split_ifs
        · exact hB a b
        · simp
      · have := h0 ρ (by nlinarith) j hj
        rw [hprod] at this; simpa [vst, hρ] using this
    · push_neg at ht
      have hDt0 : Dt = 0 := funext fun i => funext fun j => ht i j
      refine ih Dr (fun a b => hB _ _) (fun a b h => hS _ _ (by
          rcases h with h | h
          · left; rw [show (g + 1 + 1) * lB d = lB d + (g + 1) * lB d by ring]; omega
          · right; exact h)) ?_ (fun i hi j hj => ?_)
      · obtain ⟨i, j, hij⟩ := hne
        have hi : lB d ≤ i := by by_contra h; exact hij (by have := ht i j; simpa [hDt, show i < lB d by omega] using this)
        exact ⟨i - lB d, j, by simp only [hDr, rshift]; rwa [Nat.add_sub_cancel' hi]⟩
      · have := h0 (d + i) (by rw [show (g + 1 + 1) * d = d + (g + 1) * d by ring]; omega) j hj
        rw [hprod, hDt0] at this
        simp only [mm_zero_right] at this
        simpa [vst] using this

theorem vst_top_eq (g : ℕ) (X Y Y' : Mat) (i j : ℕ) (hi : i < (g + 1) * d) :
    vst d X (vst (g * d) 0 Y) i j = vst d X (vst (g * d) 0 Y') i j := by
  simp only [vst]; split_ifs with h1 h2 <;> try rfl
  exfalso; apply h2; rw [Nat.add_mul, one_mul] at hi; omega

/-- **Uniqueness of layer proofs** (Lemma "cert-unique"): two different accepted proofs for the
same input commitment and digest give a short kernel vector. -/
theorem acc_unique (hd : 0 < d) (W V : Mat) (hV : Bin V) (B : ℕ) (g : ℕ) (C : Mat) (Q T T' : ℕ → ℕ → ℕ → Mat)
    (L L' : ℕ → Mat) (hA : Acc d W V g C Q T L) (hA' : Acc d W V g C Q T' L')
    (hTs : ∀ r μ ν, Sup ((g + 1) * lB d) d (T r μ ν)) (hTs' : ∀ r μ ν, Sup ((g + 1) * lB d) d (T' r μ ν))
    (hLs : ∀ r, Sup ((g + 1) * lB d) d (L r)) (hLs' : ∀ r, Sup ((g + 1) * lB d) d (L' r))
    (hTb : ∀ r μ ν i j, |T r μ ν i j| ≤ B) (hTb' : ∀ r μ ν i j, |T' r μ ν i j| ≤ B)
    (hLb : ∀ r i j, |L r i j| ≤ B) (hLb' : ∀ r i j, |L' r i j| ≤ B)
    (hne : (∃ r < d * d, ∃ μ < d, ∃ ν < d, T r μ ν ≠ T' r μ ν) ∨ ∃ r < d * d, L r ≠ L' r) :
    Kern d W V (2 * B) := by
  have sup_sub : ∀ X Y : Mat, Sup ((g + 1) * lB d) d X → Sup ((g + 1) * lB d) d Y → Sup ((g + 1) * lB d) d (X - Y) :=
    fun X Y hX hY i j h => by simp [hX i j h, hY i j h]
  have bnd : ∀ X Y : Mat, (∀ i j, |X i j| ≤ B) → (∀ i j, |Y i j| ≤ B) → ∀ i j, |(X - Y) i j| ≤ ((2 * B : ℕ) : ℤ) := by
    intro X Y hX hY i j
    calc |(X - Y) i j| = |X i j - Y i j| := rfl
      _ ≤ |X i j| + |Y i j| := abs_sub _ _
      _ ≤ B + B := add_le_add (hX i j) (hY i j)
      _ = ((2 * B : ℕ) : ℤ) := by push_cast; ring
  have nz : ∀ X Y : Mat, X ≠ Y → ∃ i j, (X - Y) i j ≠ 0 := by
    intro X Y h; by_contra h'; push_neg at h'
    exact h (funext fun i => funext fun j => sub_eq_zero.1 (h' i j))
  by_cases hT : ∃ r < d * d, ∃ μ < d, ∃ ν < d, T r μ ν ≠ T' r μ ν
  · obtain ⟨r, hr, μ, hμ, ν, hν, hne'⟩ := hT
    refine bidiag hd W V hV (2 * B) g _ (bnd _ _ (hTb r μ ν) (hTb' r μ ν)) (sup_sub _ _ (hTs r μ ν) (hTs' r μ ν))
      (nz _ _ hne') (fun i hi j hj => ?_)
    have hi2 : i < (g + 2) * d := by nlinarith
    rw [mm_sub_right, Pi.sub_apply, Pi.sub_apply, (hA r hr).1 μ hμ ν hν i hi2 j hj, (hA' r hr).1 μ hμ ν hν i hi2 j hj,
      vst_top_eq g _ _ _ i j hi, sub_self]
  · push_neg at hT
    have hR : ∀ r < d * d, derR d W V g T r = derR d W V g T' r := by
      intro r hr; funext i j; simp only [derR]
      congr 3
      exact sum_congr rfl (fun μ hμ => hT r hr μ (mem_range.1 hμ) μ (mem_range.1 hμ))
    obtain ⟨r, hr, hne'⟩ := hne.resolve_left (by
      rintro ⟨r, hr, μ, hμ, ν, hν, h⟩; exact h (hT r hr μ hμ ν hν))
    refine bidiag hd W V hV (2 * B) g _ (bnd _ _ (hLb r) (hLb' r)) (sup_sub _ _ (hLs r) (hLs' r))
      (nz _ _ hne') (fun i hi j hj => ?_)
    have hi2 : i < (g + 2) * d := by nlinarith
    rw [mm_sub_right, Pi.sub_apply, Pi.sub_apply, (hA r hr).2 i hi2 j hj, (hA' r hr).2 i hi2 j hj, hR r hr,
      vst_top_eq g _ _ _ i j hi, sub_self]

/-- **Tree collisions** (Lemma "tree"): a `BaseCom` collision gives a kernel vector of `W`. -/
theorem kern_of_bcom (hd : 0 < d) (W V : Mat) (B : ℕ) (y y' : Vec) (h : bcom d W y = bcom d W y')
    (hne : ∃ l < L0 d, y l ≠ y' l) (hB : ∀ l, |y l - y' l| ≤ B) : Kern d W V B := by
  have hm := mC_pos hd
  refine ⟨fun k => if k % d = 0 ∧ k < mC d then y (k / d) - y' (k / d) else 0, ?_, ?_, ?_, Or.inl ?_⟩
  · obtain ⟨l, hl, hyl⟩ := hne
    have hlt : l * d < mC d := by rw [mC_eq]; exact Nat.mul_lt_mul_of_pos_right hl hd
    refine ⟨l * d, hlt, ?_⟩
    simp only [Nat.mul_mod_left, hlt, and_self, if_true, Nat.mul_div_cancel _ hd]
    exact sub_ne_zero.2 hyl
  · intro k hk; simp [show ¬ k < mC d by omega]
  · intro k; dsimp only; split_ifs
    · calc _ ≤ (B : ℤ) := hB _
        _ ≤ ((mC d * B : ℕ) : ℤ) := by push_cast; nlinarith
    · simp; positivity
  · intro ρ hρ
    have h1 := congrFun (congrFun h ρ) 0
    rw [bcom_apply hd, bcom_apply hd, if_pos hd, if_pos hd, ← sub_eq_zero, ← sum_sub_distrib] at h1
    refine Eq.trans ?_ h1
    rw [mC_eq, sum_range_mul]
    refine sum_congr rfl (fun l hl => ?_)
    rw [mem_range] at hl
    rw [sum_eq_single 0]
    · have hlt : l * d + 0 < L0 d * d := by rw [add_zero]; exact Nat.mul_lt_mul_of_pos_right hl hd
      have hlt' : l * d < mC d := by rw [mC_eq]; simpa using hlt
      simp only [add_zero]
      rw [if_pos ⟨Nat.mul_mod_left _ _, by simpa using hlt⟩, Nat.mul_div_cancel _ hd]; ring
    · intro b hb hb0; rw [mem_range] at hb; simp only [idx_mod hb]; simp [hb0]
    · intro h; exact absurd (mem_range.2 hd) h

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_ic -/
section

/-! # Corollary 6.16, part 7: input commitments (Lemma "prefix")

Leaf `k` (of `2^p`) receives `ι(bitsBE p k) = (1, a₀, …, a_{p−1}, 0, …)` as one block of length
`L0`. The node with index `K` at height `h` covers leaves `K·2^h + j`, `j < 2^h`. -/

namespace PPADSIS.SubexpSIS.U6

open Finset

theorem bitsBE_getD : ∀ (p n i : ℕ), i < p →
    (PPADSIS.SubexpSIS.bitsBE p n).getD i false = decide (n / 2 ^ (p - 1 - i) % 2 = 1)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | p + 1, n, 0, _ => by simp [PPADSIS.SubexpSIS.bitsBE]
  | p + 1, n, i + 1, h => by
    simp only [PPADSIS.SubexpSIS.bitsBE, List.getD_cons_succ]
    rw [bitsBE_getD p n i (by omega), show p + 1 - 1 - (i + 1) = p - 1 - i by omega]

section
variable (d : ℕ)

/-- `ι(a)` for an address of length `p`. -/
def iota (p : ℕ) (a : List Bool) : Vec := fun c =>
  if c = 0 then 1 else if c ≤ p then (if a.getD (c - 1) false then 1 else 0) else 0

/-- The input of the node `(K, h)`: the blocks `ι(bitsBE p (K·2^h + j))`, `j < 2^h`. -/
def inp (p K h : ℕ) : Vec := fun l =>
  if l < len d h then iota p (PPADSIS.SubexpSIS.bitsBE p (K * 2 ^ h + l / L0 d)) (l % L0 d) else 0

/-- `2^h` copies of `e_c`. -/
def uv (h c : ℕ) : Vec := fun l => if l < len d h ∧ l % L0 d = c then 1 else 0

/-- Block `j` is `e_c` if bit `p − c` of `j` is set. -/
def pv (p h c : ℕ) : Vec := fun l =>
  if l < len d h ∧ l % L0 d = c ∧ (l / L0 d) / 2 ^ (p - c) % 2 = 1 then 1 else 0

/-- Commitments to `uv`. -/
def cU (W : Mat) : ℕ → ℕ → Mat
  | 0, c => bcom d W (unit c)
  | h + 1, c => node d W (cU W h c) (cU W h c)

/-- Commitments to `pv`. -/
def cP (W : Mat) (p : ℕ) : ℕ → ℕ → Mat
  | 0, _ => 0
  | h + 1, c => if p - c = h then node d W 0 (cU d W h c) else node d W (cP W p h c) (cP W p h c)

/-- **The input commitment** `IC(p, η)` of the node `(K, h)`. -/
def icom (W : Mat) (p K h : ℕ) : Mat :=
  cU d W h 0 + ∑ c ∈ range (p + 1),
    (if 1 ≤ c ∧ c + h ≤ p then (if K / 2 ^ (p - c - h) % 2 = 1 then cU d W h c else 0)
     else if 1 ≤ c ∧ p < c + h then cP d W p h c else 0)

end

section
variable {d : ℕ}

theorem len_pos (hd : 0 < d) (h : ℕ) : 0 < len d h := by unfold len; have := L0_pos hd; positivity

theorem len_mod (h : ℕ) : len d h % L0 d = 0 := by unfold len; simp

theorem vsh_mod (hd : 0 < d) (h l : ℕ) : (len d h + l) % L0 d = l % L0 d := by
  unfold len; rw [Nat.add_comm, Nat.add_mul_mod_self_left]

theorem vsh_div (hd : 0 < d) (h l : ℕ) : (len d h + l) / L0 d = 2 ^ h + l / L0 d := by
  unfold len; rw [Nat.add_comm, Nat.add_mul_div_left _ _ (L0_pos hd)]; ring

theorem div_lt_pow (hd : 0 < d) (h l : ℕ) (hl : l < len d h) : l / L0 d < 2 ^ h := by
  unfold len at hl; exact Nat.div_lt_of_lt_mul hl

theorem com_uv (hd : 0 < d) (W : Mat) (c : ℕ) : ∀ h, com d W h (uv d h c) = cU d W h c
  | 0 => by
    simp only [com, cU]
    exact bcom_congr hd W _ _ (fun l hl => by
      simp only [uv, unit, len, pow_zero, mul_one, hl, true_and, Nat.mod_eq_of_lt hl])
  | h + 1 => by
    simp only [com, cU]
    rw [← com_uv hd W c h]
    congr 1
    · exact com_congr hd W h _ _ (fun l hl => by
        simp only [uv, hl, true_and, show l < len d (h + 1) by rw [len_succ]; omega])
    · exact com_congr hd W h _ _ (fun l hl => by
        simp only [uv, vsh, hl, true_and, vsh_mod hd, show len d h + l < len d (h + 1) by rw [len_succ]; omega])

theorem com_pv (hd : 0 < d) (W : Mat) (p c : ℕ) (hcp : c ≤ p) : ∀ h, p < c + h → com d W h (pv d p h c) = cP d W p h c
  | 0, hh => by omega
  | h + 1, hh => by
    simp only [com, cP]
    split_ifs with hpc
    · -- the top address bit of the subtree: first half zero, second half `uv`
      rw [← com_zero hd W h, ← com_uv hd W c h]
      congr 1
      · exact com_congr hd W h _ _ (fun l hl => by
          have := div_lt_pow hd h l hl
          simp only [pv, Pi.zero_apply, hpc, Nat.div_eq_of_lt this]; simp)
      · exact com_congr hd W h _ _ (fun l hl => by
          have := div_lt_pow hd h l hl
          simp only [pv, uv, vsh, hl, true_and, vsh_mod hd, vsh_div hd, hpc,
            show len d h + l < len d (h + 1) by rw [len_succ]; omega]
          rw [Nat.add_div_of_dvd_right (dvd_refl _), Nat.div_self (by positivity), Nat.div_eq_of_lt this]
          simp)
    · rw [← com_pv hd W p c hcp h (by omega)]
      have hlt : p - c < h := by omega
      congr 1
      · exact com_congr hd W h _ _ (fun l hl => by
          simp only [pv, hl, true_and, show l < len d (h + 1) by rw [len_succ]; omega])
      · exact com_congr hd W h _ _ (fun l hl => by
          simp only [pv, vsh, hl, true_and, vsh_mod hd, vsh_div hd,
            show len d h + l < len d (h + 1) by rw [len_succ]; omega]
          congr 2
          obtain ⟨e, he⟩ : ∃ e, h = p - c + 1 + e := ⟨h - (p - c + 1), by omega⟩
          rw [he, pow_add, pow_add, show 2 ^ (p - c) * 2 ^ 1 * 2 ^ e + l / L0 d = l / L0 d + 2 ^ (p - c) * (2 * 2 ^ e) by ring,
            Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left])

/-- Bits of a leaf index in a subtree. -/
theorem bit_hi (K h j e : ℕ) (hj : j < 2 ^ h) (he : h ≤ e) :
    (K * 2 ^ h + j) / 2 ^ e % 2 = K / 2 ^ (e - h) % 2 := by
  obtain ⟨f, rfl⟩ : ∃ f, e = h + f := ⟨e - h, by omega⟩
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hj, zero_add, Nat.add_sub_cancel_left]

theorem bit_lo (K h j e : ℕ) (he : e < h) : (K * 2 ^ h + j) / 2 ^ e % 2 = j / 2 ^ e % 2 := by
  obtain ⟨f, rfl⟩ : ∃ f, h = e + 1 + f := ⟨h - (e + 1), by omega⟩
  rw [show K * 2 ^ (e + 1 + f) + j = j + (K * 2 * 2 ^ f) * 2 ^ e by ring, Nat.add_mul_div_right _ _ (by positivity),
    show K * 2 * 2 ^ f = 2 * (K * 2 ^ f) by ring, Nat.add_mul_mod_self_left]

/-- The node input decomposes into the patterns. -/
theorem inp_eq (hd : 0 < d) (p K h : ℕ) (hp : p < L0 d) :
    inp d p K h = uv d h 0 + ∑ c ∈ range (p + 1),
      (if 1 ≤ c ∧ c + h ≤ p then (if K / 2 ^ (p - c - h) % 2 = 1 then uv d h c else 0)
       else if 1 ≤ c ∧ p < c + h then pv d p h c else 0) := by
  funext l
  simp only [Pi.add_apply, Finset.sum_apply]
  by_cases hl : l < len d h
  · have hj := div_lt_pow hd h l hl
    -- evaluation of each summand at `l`
    have evF : ∀ c ∈ range (p + 1), (if 1 ≤ c ∧ c + h ≤ p then (if K / 2 ^ (p - c - h) % 2 = 1 then uv d h c else 0)
        else if 1 ≤ c ∧ p < c + h then pv d p h c else 0) l =
        if l % L0 d = c ∧ 1 ≤ c ∧ c ≤ p then
          (if c + h ≤ p then (if K / 2 ^ (p - c - h) % 2 = 1 then 1 else 0)
           else (if l / L0 d / 2 ^ (p - c) % 2 = 1 then 1 else 0)) else 0 := by
      intro c hcr
      have hcp' : c ≤ p := Nat.lt_succ_iff.1 (mem_range.1 hcr)
      by_cases h1 : 1 ≤ c ∧ c + h ≤ p
      · rw [if_pos h1]
        by_cases hk : K / 2 ^ (p - c - h) % 2 = 1
        · rw [if_pos hk]; simp only [uv, hl, true_and]
          by_cases hc : l % L0 d = c
          · rw [if_pos hc, if_pos ⟨hc, h1.1, by omega⟩, if_pos h1.2, if_pos hk]
          · rw [if_neg hc, if_neg (fun h' => hc h'.1)]
        · rw [if_neg hk]
          by_cases hc : l % L0 d = c
          · rw [if_pos ⟨hc, h1.1, by omega⟩, if_pos h1.2, if_neg hk]; rfl
          · rw [if_neg (fun h' => hc h'.1)]; rfl
      · rw [if_neg h1]
        by_cases h2 : 1 ≤ c ∧ p < c + h
        · rw [if_pos h2]; simp only [pv, hl, true_and]
          by_cases hc : l % L0 d = c
          · by_cases hcp : c ≤ p
            · rw [if_pos (show l % L0 d = c ∧ 1 ≤ c ∧ c ≤ p from ⟨hc, h2.1, hcp⟩),
                if_neg (show ¬ (c + h ≤ p) by omega)]
              by_cases hb : l / L0 d / 2 ^ (p - c) % 2 = 1 <;> simp [hc, hb]
            · exact absurd hcp' hcp
          · rw [if_neg (fun h' => hc h'.1), if_neg (fun h' => hc h'.1)]
        · rw [if_neg h2]
          by_cases hc : l % L0 d = c ∧ 1 ≤ c ∧ c ≤ p
          · exfalso; omega
          · rw [if_neg hc]; rfl
    rw [sum_congr rfl evF]
    simp only [inp, hl, if_true, iota, uv, true_and]
    have hcl := Nat.mod_lt l (L0_pos hd)
    by_cases h0 : l % L0 d = 0
    · rw [if_pos h0, if_pos h0]
      symm; rw [add_eq_left]
      refine sum_eq_zero (fun c _ => ?_)
      rw [if_neg]; omega
    · rw [if_neg h0, if_neg h0, zero_add]
      by_cases hcp : l % L0 d ≤ p
      · rw [if_pos hcp, sum_eq_single (l % L0 d)]
        · rw [if_pos (show l % L0 d = l % L0 d ∧ 1 ≤ l % L0 d ∧ l % L0 d ≤ p from ⟨rfl, by omega, hcp⟩),
            bitsBE_getD p _ _ (by omega),
            show p - 1 - (l % L0 d - 1) = p - l % L0 d by omega]
          by_cases hh : l % L0 d + h ≤ p
          · rw [if_pos hh, bit_hi K h _ _ hj (by omega)]
            by_cases hb : K / 2 ^ (p - l % L0 d - h) % 2 = 1 <;> simp [hb]
          · rw [if_neg hh, bit_lo K h _ _ (by omega)]
            by_cases hb : l / L0 d / 2 ^ (p - l % L0 d) % 2 = 1 <;> simp [hb]
        · intro c _ hcc; rw [if_neg]; rintro ⟨h', -⟩; exact hcc h'.symm
        · intro h'; exact absurd (mem_range.2 (by omega)) h'
      · rw [if_neg hcp]; symm
        refine sum_eq_zero (fun c hcr => ?_)
        rw [if_neg]; rintro ⟨h', -, h''⟩; omega
  · simp only [inp, hl, if_false, uv, false_and, zero_add]; symm
    refine sum_eq_zero (fun c _ => ?_)
    split_ifs <;> simp [uv, pv, hl]

theorem com_sum (hd : 0 < d) (W : Mat) (g : ℕ) {ι : Type*} (s : Finset ι) (v : ι → Vec) :
    com d W g (∑ i ∈ s, v i) = ∑ i ∈ s, com d W g (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [com_zero hd]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, com_add hd, ih]

/-- **Input commitments** (Lemma "prefix"): `IC` equals the commitment to the node's input. -/
theorem icom_eq (hd : 0 < d) (W : Mat) (p K h : ℕ) (hp : p < L0 d) :
    com d W h (inp d p K h) = icom d W p K h := by
  rw [inp_eq hd p K h hp, com_add hd, com_sum hd, com_uv hd]
  unfold icom
  congr 1
  refine sum_congr rfl (fun c hc => ?_)
  split_ifs with h1 h2 h3
  · exact com_uv hd W c h
  · exact com_zero hd W h
  · exact com_pv hd W p c (by simpa [Nat.lt_succ_iff] using hc) h h3.2
  · exact com_zero hd W h

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_lay -/
section

/-! # Corollary 6.16, part 8: blockwise extensions and honest layer proofs (MFC completeness)

A layer `(a, τ, K)` reads one block of length `len a` (`a ∈ {0,1}`) and writes one block of length
`L0`. Its blockwise extension `bw m` applies it to `2^m` consecutive input blocks. -/

namespace PPADSIS.SubexpSIS.U6

open Finset

section
variable (d : ℕ)

/-- The blockwise extension `LF_m` of the layer. -/
def bw (a : ℕ) (τ : ℕ → Term) (K : ℕ) (x : Vec) : Vec := fun l =>
  lout τ K (vsh ((l / L0 d) * len d a) x) (l % L0 d)

/-- A layer proof with its derived data: tables `Q, T, R, L` and claimed output `y`. -/
structure LP where
  Q : ℕ → ℕ → ℕ → Mat
  T : ℕ → ℕ → ℕ → Mat
  R : ℕ → Mat
  L : ℕ → Mat
  y : ℕ → ℤ

/-- The honest digest of `2^m` copies of the layer. -/
def hQ (W V : Mat) (a : ℕ) (τ : ℕ → Term) (K : ℕ) : ℕ → ℕ → ℕ → ℕ → Mat
  | 0 => baseQ d W V a τ K
  | m + 1 => dmergeQ d W V (hQ W V a τ K m)

/-- The honest layer proof of `x` for `2^m` copies (`Prove_m`). -/
def hP (W V : Mat) (a : ℕ) (τ : ℕ → Term) (K : ℕ) : ℕ → Vec → LP
  | 0, x => ⟨baseQ d W V a τ K, baseT d W V a τ K x, baseR d W V a τ K x, baseL d W V a τ K x, baseY d W τ K x⟩
  | m + 1, x =>
    let x1 := vsh (len d (a + m)) x
    let P0 := hP W V a τ K m x
    let P1 := hP W V a τ K m x1
    let C0 := com d W (a + m) x
    let C1 := com d W (a + m) x1
    ⟨dmergeQ d W V P0.Q, mergeT d W V C0 C1 P0.Q P0.T P1.T, mergeR d W V P0.R P1.R,
      mergeL d W V C0 C1 P0.R P1.R P0.L P1.L, mergeY d W P0.y P1.y⟩

end

section
variable {d : ℕ}

theorem hP_Q (W V : Mat) (a : ℕ) (τ : ℕ → Term) (K : ℕ) : ∀ m x, (hP d W V a τ K m x).Q = hQ d W V a τ K m
  | 0, _ => rfl
  | m + 1, x => by simp only [hP, hQ, hP_Q W V a τ K m x]

theorem sup_sum {ι : Type*} (s : Finset ι) (r c : ℕ) (A : ι → Mat) (h : ∀ i ∈ s, Sup r c (A i)) :
    Sup r c (∑ i ∈ s, A i) := by
  intro i j hij; simp only [Finset.sum_apply]; exact sum_eq_zero (fun k hk => h k hk i j hij)

theorem sup_sm (r c : ℕ) (a : ℤ) (A : Mat) (h : Sup r c A) : Sup r c (sm a A) := by
  intro i j hij; simp [sm, h i j hij]

theorem cb_sup (A : Mat) (hA : ∀ i j, d ≤ i → A i j = 0) (k : ℕ) : Sup d d (cb d A k) := by
  intro i j h; simp only [cb]; split_ifs
  · exact hA _ _ (by omega)
  · rfl

theorem vbar_rows (V : Mat) (hV : Sup d (mC d) V) : ∀ g i j, d ≤ i → vbar d V g i j = 0
  | 0, i, j, h => hV i j (Or.inl h)
  | g + 1, i, j, h => by
    simp only [vbar, hst]; split_ifs
    · simp only [mm]; exact sum_eq_zero (fun l _ => by rw [show Hb d V 0 i l = 0 from (Hb_sup V hV 0) i l (Or.inl h)]; ring)
    · simp only [mm]; exact sum_eq_zero (fun l _ => by rw [show Hb d V 1 i l = 0 from (Hb_sup V hV 1) i l (Or.inl h)]; ring)

theorem hP_R_sup (V W : Mat) (hV : Sup d (mC d) V) (a : ℕ) (τ : ℕ → Term) (K : ℕ) :
    ∀ m x r, Sup d d ((hP d W V a τ K m x).R r)
  | 0, x, r => by
    show Sup d d (baseR d W V a τ K x r)
    exact sup_sum _ _ _ _ (fun k _ => sup_sm _ _ _ _ (cb_sup _ (vbar_rows V hV a) _))
  | m + 1, x, r => by
    show Sup d d (mergeR d W V (hP d W V a τ K m x).R (hP d W V a τ K m (vsh (len d (a + m)) x)).R r)
    refine sup_sum _ _ _ _ (fun b _ => sup_sum _ _ _ _ (fun r' _ => sup_sm _ _ _ _
      (mm_sup _ _ _ _ _ (fun i j h => Hb_sup V hV b i j (Or.inl h)) (fun i j h => ?_))))
    split_ifs
    · exact hP_R_sup V W hV a τ K m _ r' i j (Or.inr h)
    · exact hP_R_sup V W hV a τ K m _ r' i j (Or.inr h)

/-- The two halves of a blockwise extension. -/
theorem bw_half0 (hd : 0 < d) (a : ℕ) (τ : ℕ → Term) (K m : ℕ) (x : Vec) :
    ∀ l < len d m, bw d a τ K x l = bw d a τ K x l := fun _ _ => rfl

theorem bw_half1 (hd : 0 < d) (a : ℕ) (τ : ℕ → Term) (K m : ℕ) (x : Vec) :
    ∀ l < len d m, vsh (len d m) (bw d a τ K x) l = bw d a τ K (vsh (len d (a + m)) x) l := by
  intro l _
  simp only [vsh, bw, vsh_mod hd, vsh_div hd]
  congr 1; funext i; simp only [vsh]; congr 1
  simp only [len, pow_add]; ring

/-- **MFC completeness** (Theorem "sis-mfc", completeness; Lemmas "cert" and "merge"): the honest
proof for `2^m` copies satisfies the verification identities, with claimed output the vectorized
commitment to `LF_m(x)`. -/
theorem hP_inv (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (hV : Sup d (mC d) V) (a : ℕ)
    (τ : ℕ → Term) (K : ℕ) (hτ : ∀ k < K, (τ k).1 < len d a ∧ (τ k).2.1 < len d a) :
    ∀ m x, Inv d W V (a + m) (com d W (a + m) x) (hP d W V a τ K m x).Q (hP d W V a τ K m x).T
        (hP d W V a τ K m x).R (hP d W V a τ K m x).L (hP d W V a τ K m x).y ∧
      ∀ r < d * d, (hP d W V a τ K m x).y r = vecM d (com d W m (bw d a τ K x)) r
  | 0, x => by
    refine ⟨base_inv hd W V hW hV a τ K hτ x, fun r _ => ?_⟩
    simp only [hP, com]
    rw [baseY_eq hd]
    congr 1
    refine bcom_congr hd W _ _ (fun l hl => ?_)
    simp only [bw, Nat.div_eq_of_lt hl, zero_mul, Nat.mod_eq_of_lt hl]
    congr 1; funext i; simp [vsh]
  | m + 1, x => by
    obtain ⟨i0, y0⟩ := hP_inv hd W V hW hV a τ K hτ m x
    obtain ⟨i1, y1⟩ := hP_inv hd W V hW hV a τ K hτ m (vsh (len d (a + m)) x)
    have hQ1 : (hP d W V a τ K m (vsh (len d (a + m)) x)).Q = (hP d W V a τ K m x).Q := by rw [hP_Q, hP_Q]
    rw [hQ1] at i1
    refine ⟨?_, fun r hr => ?_⟩
    · have := merge_inv hd W V hW hV (a + m) _ _ (com_sup hd W hW _ x) (com_sup hd W hW _ _) _ _ _ _ _ _ _ _ _ i0 i1
      rw [show a + (m + 1) = a + m + 1 by ring]
      exact this
    · simp only [hP]
      rw [mergeY_eq hd W _ _ r hr]
      congr 2
      · rw [show unvec d (hP d W V a τ K m x).y = unvec d (vecM d (com d W m (bw d a τ K x))) by
          funext i j; simp only [unvec]; split_ifs with h
          · exact y0 _ (by nlinarith)
          · rfl]
        rw [unvec_vecM _ (com_sup hd W hW m _)]
      · rw [show unvec d (hP d W V a τ K m (vsh (len d (a + m)) x)).y =
            unvec d (vecM d (com d W m (bw d a τ K (vsh (len d (a + m)) x)))) by
          funext i j; simp only [unvec]; split_ifs with h
          · exact y1 _ (by nlinarith)
          · rfl]
        rw [unvec_vecM _ (com_sup hd W hW m _)]
        exact com_congr hd W m _ _ (fun l hl => (bw_half1 hd a τ K m x l hl).symm)

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.Compile_blocks -/
section

namespace PPADSIS.SubexpSIS.Compile
open PPADSIS.SubexpSIS

/-! ### Running a gate list -/

def run (gs : List Gate) (x : List Bool) : List Bool := gs.foldl (fun ws g => ws ++ [g.value ws]) x

theorem run_nil (x : List Bool) : run [] x = x := rfl
theorem run_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    run (g :: gs) x = run gs (x ++ [g.value x]) := rfl
theorem run_append (g1 g2 : List Gate) (x : List Bool) : run (g1 ++ g2) x = run g2 (run g1 x) := by
  simp [run, List.foldl_append]

theorem run_prefix : ∀ (gs : List Gate) (x : List Bool), ∃ r, run gs x = x ++ r
  | [], x => ⟨[], by simp [run_nil]⟩
  | g :: gs, x => by
    obtain ⟨r, hr⟩ := run_prefix gs (x ++ [g.value x])
    exact ⟨[g.value x] ++ r, by rw [run_cons, hr, List.append_assoc]⟩

theorem run_length : ∀ (gs : List Gate) (x : List Bool), (run gs x).length = x.length + gs.length
  | [], x => by simp [run_nil]
  | g :: gs, x => by rw [run_cons, run_length]; simp; omega

theorem getD_append_lt {l r : List Bool} {i : ℕ} (h : i < l.length) :
    (l ++ r).getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem run_getD_lt (gs : List Gate) (x : List Bool) {i : ℕ} (h : i < x.length) :
    (run gs x).getD i false = x.getD i false := by
  obtain ⟨r, hr⟩ := run_prefix gs x
  rw [hr, getD_append_lt h]


theorem value_append (g : Gate) (x y : List Bool) (hg : g.WF x.length) :
    g.value (x ++ y) = g.value x := by
  cases g with
  | const b => rfl
  | not i => simp only [Gate.value]; rw [getD_append_lt hg]
  | and i j => simp only [Gate.value]; rw [getD_append_lt hg.1, getD_append_lt hg.2]
  | or i j => simp only [Gate.value]; rw [getD_append_lt hg.1, getD_append_lt hg.2]



/-! ### Conjunction of literals -/






/-! ### Disjunction of wires -/





/-! ### Well-formedness of appended gates -/

/-- Gate `k` of `gs`, appended after `b` wires, reads only earlier wires. -/
def GWF (gs : List Gate) (b : ℕ) : Prop := ∀ k (hk : k < gs.length), (gs[k]'hk).WF (b + k)




/-! ### Truth-table blocks -/


















/-! ### Parallel truth-table blocks -/



end PPADSIS.SubexpSIS.Compile

end

/-! ## Solutions.U6_cc -/
section

/-! # Corollary 6.16, part 9: compiling Boolean circuits into quadratic layers (Lemma "compile")

Wire layout of a block: coordinate `0` is the constant wire `1`, coordinate `1 + i` is wire `i`.
A layer is a list of terms `(i, j, o, s)`: output `o` gets `s·x_i·x_j`. One layer per gate copies
every wire (`x₀·x_c`) and writes the new wire; a last layer places the outputs. -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile

/-- The block encoding of a list of wire values. -/
def ew (ws : List Bool) : Vec := fun c =>
  if c = 0 then 1 else if c ≤ ws.length then (if ws.getD (c - 1) false then 1 else 0) else 0

/-- The output of a layer given as a list of terms. -/
def ltl (ts : List Term) (x : Vec) : Vec := (ts.map (fun t => (t.2.2.2 * x t.1 * x t.2.1) • unit t.2.2.1)).sum

def copyTerms (w : ℕ) : List Term := (List.range w).map (fun c => (0, c, c, 1))

def gateTerms (w : ℕ) : Gate → List Term
  | .const b => if b then [(0, 0, w, 1)] else []
  | .not i => [(0, 0, w, 1), (0, 1 + i, w, -1)]
  | .and i j => [(1 + i, 1 + j, w, 1)]
  | .or i j => [(0, 1 + i, w, 1), (0, 1 + j, w, 1), (1 + i, 1 + j, w, -1)]

/-- The layer for a gate writing wire `n` (so `n + 1` coordinates are copied). -/
def gateLayer (n : ℕ) (g : Gate) : List Term := copyTerms (n + 1) ++ gateTerms (n + 1) g

def outLayer (outs : List ℕ) : List Term :=
  (0, 0, 0, 1) :: (List.range outs.length).map (fun t => (0, 1 + outs.getD t 0, 1 + t, 1))

/-- The gate layers of a circuit whose input has `n` wires. -/
def gateLayers (n : ℕ) (gs : List Gate) : List (List Term) := gs.mapIdx (fun k g => gateLayer (n + k) g)

/-- The layers of a local circuit (after its input placement). -/
def circLayers (C : Circuit) : List (List Term) := gateLayers C.nIn C.gates ++ [outLayer C.outs]

/-- The first layer of a combining circuit: two child blocks `(1,u,0…)`, `(1,u',0…)` of length `L0`
become `(1, u, u', 0…)`. -/
def firstLayer (L : ℕ) (v : ℕ) : List Term :=
  (0, 0, 0, 1) :: ((List.range v).map (fun t => (0, 1 + t, 1 + t, 1)) ++
    (List.range v).map (fun t => (L, L + (1 + t), 1 + v + t, 1)))

/-- Running a list of layers. -/
def runL (ls : List (List Term)) (x : Vec) : Vec := ls.foldl (fun y l => ltl l y) x

section

theorem ltl_nil (x : Vec) : ltl [] x = 0 := rfl

theorem ltl_cons (t : Term) (ts : List Term) (x : Vec) :
    ltl (t :: ts) x = (t.2.2.2 * x t.1 * x t.2.1) • unit t.2.2.1 + ltl ts x := by
  simp [ltl]

theorem ltl_append (A B : List Term) (x : Vec) : ltl (A ++ B) x = ltl A x + ltl B x := by
  simp [ltl, List.map_append, List.sum_append]

theorem ltl_apply (ts : List Term) (x : Vec) (o : ℕ) :
    ltl ts x o = (ts.map (fun t => if t.2.2.1 = o then t.2.2.2 * x t.1 * x t.2.1 else 0)).sum := by
  induction ts with
  | nil => simp [ltl]
  | cons t ts ih =>
    rw [ltl_cons, Pi.add_apply, ih, List.map_cons, List.sum_cons]
    congr 1; simp only [Pi.smul_apply, unit, smul_eq_mul]
    by_cases h : t.2.2.1 = o
    · subst h; simp
    · simp [h, Ne.symm h]

/-- Relation to the `Finset` form used by the commitment. -/
theorem ltl_eq_lout (ts : List Term) (x : Vec) :
    ltl ts x = lout (fun k => ts.getD k (0, 0, 0, 0)) ts.length x := by
  induction ts with
  | nil => simp [ltl, lout]
  | cons t ts ih =>
    rw [ltl_cons, ih, lout, lout, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [add_comm]

theorem ew_zero (ws : List Bool) : ew ws 0 = 1 := by simp [ew]

theorem ew_succ (ws : List Bool) (i : ℕ) : ew ws (i + 1) = if ws.getD i false then 1 else 0 := by
  by_cases h : i + 1 ≤ ws.length
  · simp [ew, h]
  · have : ws[i]? = none := List.getElem?_eq_none (by omega)
    simp [ew, h, this]

theorem ew_one_add (ws : List Bool) (i : ℕ) : ew ws (1 + i) = if ws.getD i false then 1 else 0 := by
  rw [add_comm]; exact ew_succ ws i

theorem ew_snoc (ws : List Bool) (b : Bool) (c : ℕ) (hc : c ≤ ws.length) : ew (ws ++ [b]) c = ew ws c := by
  rcases c with _ | i
  · simp [ew]
  · rw [ew_succ, ew_succ, List.getD_append _ _ _ _ (by omega)]

theorem ew_snoc_last (ws : List Bool) (b : Bool) : ew (ws ++ [b]) (ws.length + 1) = if b then 1 else 0 := by
  rw [ew_succ]; simp

theorem ew_gt (ws : List Bool) (c : ℕ) (hc : ws.length < c) : ew ws c = 0 := by
  simp only [ew]; rw [if_neg (by omega), if_neg (by omega)]

theorem copy_apply (w : ℕ) (x : Vec) (o : ℕ) : ltl (copyTerms w) x o = if o < w then x 0 * x o else 0 := by
  induction w with
  | zero => simp [copyTerms, ltl]
  | succ w ih =>
    rw [copyTerms, List.range_succ, List.map_append, ltl_append, Pi.add_apply, ← copyTerms, ih]
    simp only [List.map_cons, List.map_nil, ltl_cons, ltl_nil, add_zero, Pi.smul_apply, unit, smul_eq_mul]
    by_cases h : o = w
    · subst h; simp
    · by_cases h' : o < w
      · simp [h, h', show o < w + 1 by omega]
      · simp [h, h', show ¬ o < w + 1 by omega]

/-- A layer that writes `f t` to coordinate `s + t`. -/
theorem place_apply (n s : ℕ) (f : ℕ → Term) (hf : ∀ t, (f t).2.2.1 = s + t) (x : Vec) (o : ℕ) :
    ltl ((List.range n).map f) x o =
      if s ≤ o ∧ o < s + n then (f (o - s)).2.2.2 * x (f (o - s)).1 * x (f (o - s)).2.1 else 0 := by
  induction n with
  | zero => simp [ltl]
  | succ n ih =>
    rw [List.range_succ, List.map_append, ltl_append, Pi.add_apply, ih]
    simp only [List.map_cons, List.map_nil, ltl_cons, ltl_nil, add_zero, Pi.smul_apply, unit, smul_eq_mul, hf]
    by_cases h : o = s + n
    · subst h; simp
    · by_cases h' : s ≤ o ∧ o < s + n
      · simp [h, h', show s ≤ o ∧ o < s + (n + 1) from ⟨h'.1, by omega⟩]
      · simp [h, h', show ¬ (s ≤ o ∧ o < s + (n + 1)) by omega]

theorem gate_apply (n : ℕ) (g : Gate) (ws : List Bool) (o : ℕ) :
    ltl (gateTerms n g) (ew ws) o = if o = n then (if g.value ws then 1 else 0) else 0 := by
  by_cases ho : o = n
  · subst ho
    cases g with
    | const b => cases b <;> simp [gateTerms, ltl, unit, Gate.value, ew_zero]
    | not i =>
      simp only [gateTerms, ltl_cons, ltl_nil, Pi.add_apply, Pi.smul_apply, unit, smul_eq_mul, ew_zero,
        ew_one_add, Gate.value]
      rcases Bool.eq_false_or_eq_true (ws.getD i false) with hb | hb <;>
        simp only [List.getD_eq_getElem?_getD] at hb <;> simp [hb]
    | and i j =>
      simp only [gateTerms, ltl_cons, ltl_nil, Pi.add_apply, Pi.smul_apply, unit, smul_eq_mul, ew_one_add, Gate.value]
      rcases Bool.eq_false_or_eq_true (ws.getD i false) with hb | hb <;>
        rcases Bool.eq_false_or_eq_true (ws.getD j false) with hc | hc <;>
        simp only [List.getD_eq_getElem?_getD] at hb hc <;> simp [hb, hc]
    | or i j =>
      simp only [gateTerms, ltl_cons, ltl_nil, Pi.add_apply, Pi.smul_apply, unit, smul_eq_mul, ew_zero,
        ew_one_add, Gate.value]
      rcases Bool.eq_false_or_eq_true (ws.getD i false) with hb | hb <;>
        rcases Bool.eq_false_or_eq_true (ws.getD j false) with hc | hc <;>
        simp only [List.getD_eq_getElem?_getD] at hb hc <;> simp [hb, hc]
  · rw [if_neg ho]
    cases g with
    | const b => cases b <;> simp [gateTerms, ltl, unit, ho]
    | not i => simp [gateTerms, ltl, unit, ho]
    | and i j => simp [gateTerms, ltl, unit, ho]
    | or i j => simp [gateTerms, ltl, unit, ho]

/-- **A gate layer** appends the gate's value. -/
theorem gateLayer_eval (g : Gate) (ws : List Bool) :
    ltl (gateLayer ws.length g) (ew ws) = ew (ws ++ [g.value ws]) := by
  funext o
  rw [gateLayer, ltl_append, Pi.add_apply, copy_apply, gate_apply]
  by_cases h1 : o < ws.length + 1
  · rw [if_pos h1, if_neg (by omega), add_zero, ew_zero, one_mul, ew_snoc _ _ _ (by omega)]
  · by_cases h2 : o = ws.length + 1
    · subst h2; rw [if_neg h1, if_pos rfl, zero_add, ew_snoc_last]
    · rw [if_neg h1, if_neg h2, add_zero, ew_gt _ _ (by simp; omega)]

theorem runL_cons (l : List Term) (ls : List (List Term)) (x : Vec) : runL (l :: ls) x = runL ls (ltl l x) := rfl

theorem runL_append (A B : List (List Term)) (x : Vec) : runL (A ++ B) x = runL B (runL A x) := by
  simp [runL, List.foldl_append]

theorem gateLayers_eval : ∀ (gs : List Gate) (ws : List Bool),
    runL (gateLayers ws.length gs) (ew ws) = ew (run gs ws)
  | [], ws => rfl
  | g :: gs, ws => by
    have e : gateLayers ws.length (g :: gs) = gateLayer ws.length g :: gateLayers (ws ++ [g.value ws]).length gs := by
      simp only [gateLayers, List.mapIdx_cons, add_zero, List.length_append, List.length_singleton]
      congr 1; congr 1; funext k h; congr 1; ring
    rw [e, runL_cons, gateLayer_eval, gateLayers_eval gs]
    rfl

theorem outLayer_eval (outs : List ℕ) (ws : List Bool) :
    ltl (outLayer outs) (ew ws) = ew (outs.map (fun o => ws.getD o false)) := by
  funext c
  rw [outLayer, ltl_cons, Pi.add_apply, place_apply _ 1 _ (fun t => rfl)]
  simp only [Pi.smul_apply, unit, smul_eq_mul, ew_zero, one_mul, mul_one]
  rcases c with _ | c
  · simp [ew]
  · rw [ew_succ]
    simp only [Nat.add_one_ne_zero, if_false, zero_add, List.length_map]
    by_cases hc : c < outs.length
    · rw [if_pos ⟨by omega, by omega⟩, show c + 1 - 1 = c by omega, ew_one_add]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
    · rw [if_neg (by omega), List.getD_eq_default _ _ (by simp; omega)]; simp

/-- **A local circuit's layers** compute the circuit. -/
theorem circLayers_eval (C : Circuit) (x : List Bool) (hx : x.length = C.nIn) :
    runL (circLayers C) (ew x) = ew (C.eval x) := by
  rw [circLayers, runL_append, ← hx, gateLayers_eval, runL_cons, outLayer_eval]
  rfl

/-- Two blocks of length `L` side by side. -/
def cat2 (L : ℕ) (x y : Vec) : Vec := fun l => if l < L then x l else y (l - L)

theorem cat2_lo (L : ℕ) (x y : Vec) (l : ℕ) (h : l < L) : cat2 L x y l = x l := by simp [cat2, h]
theorem cat2_hi (L : ℕ) (x y : Vec) (l : ℕ) : cat2 L x y (L + l) = y l := by simp [cat2]

/-- **The first layer of a combining circuit** concatenates the two child values. -/
theorem firstLayer_eval (L : ℕ) (u u' : List Bool) (hv : u'.length = u.length) (hL : u.length < L) :
    ltl (firstLayer L u.length) (cat2 L (ew u) (ew u')) = ew (u ++ u') := by
  funext c
  rw [firstLayer, ltl_cons, ltl_append, Pi.add_apply, Pi.add_apply, place_apply _ 1 _ (fun t => rfl),
    place_apply _ (1 + u.length) _ (fun t => by simp)]
  simp only [Pi.smul_apply, unit, smul_eq_mul]
  have x0 : cat2 L (ew u) (ew u') 0 = 1 := by rw [cat2_lo _ _ _ _ (by omega), ew_zero]
  have xL : cat2 L (ew u) (ew u') L = 1 := by simp [cat2, ew_zero]
  rcases c with _ | c
  · simp [x0, ew_zero]
  · rw [ew_succ, if_neg (show ¬ (c + 1 = 0) by omega)]
    by_cases h1 : c < u.length
    · rw [if_pos (show 1 ≤ c + 1 ∧ c + 1 < 1 + u.length by omega),
        if_neg (show ¬ (1 + u.length ≤ c + 1 ∧ c + 1 < 1 + u.length + u.length) by omega),
        show c + 1 - 1 = c by omega]
      simp only [x0, cat2_lo _ _ _ _ (show 1 + c < L by omega), ew_one_add, List.getD_append _ _ _ _ h1]
      ring
    · by_cases h2 : c < 2 * u.length
      · rw [if_neg (show ¬ (1 ≤ c + 1 ∧ c + 1 < 1 + u.length) by omega),
          if_pos (show 1 + u.length ≤ c + 1 ∧ c + 1 < 1 + u.length + u.length by omega),
          show c + 1 - (1 + u.length) = c - u.length by omega]
        simp only [xL, cat2_hi, ew_one_add, List.getD_append_right _ _ _ _ (show u.length ≤ c by omega)]
        ring
      · rw [if_neg (show ¬ (1 ≤ c + 1 ∧ c + 1 < 1 + u.length) by omega),
          if_neg (show ¬ (1 + u.length ≤ c + 1 ∧ c + 1 < 1 + u.length + u.length) by omega),
          List.getD_eq_default _ _ (by simp; omega)]
        simp

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_tree -/
section

/-! # Corollary 6.16, part 10: the compiled tree and its blockwise semantics -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile

theorem bitsBE_snoc : ∀ (w N b : ℕ), b < 2 → bitsBE (w + 1) (2 * N + b) = bitsBE w N ++ [decide (b = 1)]
  | 0, N, b, hb => by
    simp only [bitsBE, pow_zero, Nat.div_one, List.nil_append]
    rw [show (2 * N + b) % 2 = b by omega]
  | w + 1, N, b, hb => by
    rw [bitsBE, bitsBE_snoc w N b hb, bitsBE, List.cons_append]
    congr 2
    rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm (2 ^ w) 2, ← Nat.div_div_eq_div_mul,
      show (2 * N + b) / 2 = N by omega]

theorem bitsBE_len : ∀ (w a : ℕ), (bitsBE w a).length = w
  | 0, _ => rfl
  | w + 1, a => by simp [bitsBE, bitsBE_len w a]

/-- A layer step: input height `a` and terms. -/
abbrev Step := ℕ × List Term

def tauOf (ts : List Term) : ℕ → Term := fun k => ts.getD k (0, 0, 0, 0)

section
variable (d : ℕ)

/-- `x` consists of `n` blocks of length `bl`, given by `B`. -/
def Blocks (bl n : ℕ) (B : ℕ → Vec) (x : Vec) : Prop := ∀ j < n, ∀ c < bl, x (j * bl + c) = B j c

/-- The blockwise application of a step. -/
def bwS (s : Step) (x : Vec) : Vec := bw d s.1 (tauOf s.2) s.2.length x

/-- Running steps blockwise. -/
def runS (ss : List Step) (x : Vec) : Vec := ss.foldl (fun y s => bwS d s y) x

/-- The steps of the local circuit at height `k` of a regular tree circuit. -/
def lev (C : RTC) (k : ℕ) : List Step :=
  if k = 0 then (circLayers C.leaf).map (fun l => (0, l))
  else (1, firstLayer (L0 d) (C.width (k - 1))) :: (circLayers (C.combAt k)).map (fun l => (0, l))

/-- All layers of a step list are in range: terms read coordinates `< len a` and write `< L0`. -/
def StepOK (s : Step) : Prop := ∀ t ∈ s.2, t.1 < len d s.1 ∧ t.2.1 < len d s.1 ∧ t.2.2.1 < L0 d

end

section
variable {d : ℕ}

theorem ltl_congr (ts : List Term) (n : ℕ) (hts : ∀ t ∈ ts, t.1 < n ∧ t.2.1 < n) (x y : Vec)
    (h : ∀ i < n, x i = y i) : ltl ts x = ltl ts y := by
  unfold ltl; congr 1
  refine List.map_congr_left (fun t ht => ?_)
  rw [h _ (hts t ht).1, h _ (hts t ht).2]

/-- A step acts block by block. -/
theorem bwS_blocks (s : Step) (hs : StepOK d s) (n : ℕ) (B : ℕ → Vec) (x : Vec)
    (hx : Blocks (len d s.1) n B x) (hd : 0 < d) :
    Blocks (L0 d) n (fun j => ltl s.2 (B j)) (bwS d s x) := by
  intro j hj c hc
  simp only [bwS, bw, idx_div hc, idx_mod hc]
  rw [show tauOf s.2 = fun k => s.2.getD k (0, 0, 0, 0) from rfl, ← ltl_eq_lout]
  have := ltl_congr s.2 (len d s.1) (fun t ht => ⟨(hs t ht).1, (hs t ht).2.1⟩) (vsh (j * len d s.1) x) (B j)
    (fun i hi => by simp only [vsh]; exact hx j hj i hi)
  rw [this]

theorem runS_cons (s : Step) (ss : List Step) (x : Vec) : runS d (s :: ss) x = runS d ss (bwS d s x) := rfl

theorem runS_append (A B : List Step) (x : Vec) : runS d (A ++ B) x = runS d B (runS d A x) := by
  simp [runS, List.foldl_append]

/-- Height-0 steps act block by block as the layers. -/
theorem runS_blocks0 (hd : 0 < d) : ∀ (ls : List (List Term)), (∀ l ∈ ls, StepOK d (0, l)) →
    ∀ (n : ℕ) (B : ℕ → Vec) (x : Vec), Blocks (L0 d) n B x →
      Blocks (L0 d) n (fun j => runL ls (B j)) (runS d (ls.map (fun l => (0, l))) x)
  | [], _, n, B, x, hx => hx
  | l :: ls, hok, n, B, x, hx => by
    rw [List.map_cons, runS_cons]
    have h1 := bwS_blocks (0, l) (hok l (by simp)) n B x (by simpa [len] using hx) hd
    exact runS_blocks0 hd ls (fun l' hl' => hok l' (by simp [hl'])) n _ _ h1

/-- Regrouping `2n` blocks of length `L0` as `n` blocks of length `2 L0`. -/
theorem blocks_pair (n : ℕ) (B : ℕ → Vec) (x : Vec) (hx : Blocks (L0 d) (2 * n) B x) :
    Blocks (len d 1) n (fun j => cat2 (L0 d) (B (2 * j)) (B (2 * j + 1))) x := by
  intro j hj c hc
  simp only [len, pow_one] at hc ⊢
  simp only [cat2]
  by_cases h : c < L0 d
  · rw [if_pos h, ← hx (2 * j) (by omega) c h]; congr 1; ring
  · rw [if_neg h, ← hx (2 * j + 1) (by omega) (c - L0 d) (by omega)]; congr 1
    rw [show L0 d * 2 = 2 * L0 d by ring, ← Nat.add_sub_assoc (by omega)]; ring_nf; omega

theorem nodeVal_len (C : RTC) : ∀ k η, (C.nodeVal k η).length = C.width k
  | 0, η => by simp [RTC.nodeVal, RTC.width, Circuit.eval]
  | k + 1, η => by simp [RTC.nodeVal, RTC.width, Circuit.eval]

theorem outs_len_le (D : Circuit) (h : D.WF) : D.outs.length ≤ D.nIn + D.gates.length := by
  classical
  have h1 : D.outs.toFinset.card = D.outs.length := List.toFinset_card_of_nodup h.2.2
  have h2 : D.outs.toFinset ⊆ Finset.range (D.nIn + D.gates.length) := by
    intro o ho; rw [List.mem_toFinset] at ho; exact Finset.mem_range.2 (h.2.1 o ho)
  have := Finset.card_le_card h2; simp at this; omega

/-- The layers of a well-formed circuit are in range when its wires fit in a block. -/
theorem circLayers_ok (D : Circuit) (hD : D.WF) (hL : D.nIn + D.gates.length + 2 ≤ L0 d) :
    ∀ l ∈ circLayers D, StepOK d (0, l) := by
  have hlen : len d 0 = L0 d := by simp [len]
  intro l hl
  simp only [circLayers, List.mem_append, List.mem_singleton] at hl
  rcases hl with hl | rfl
  · simp only [gateLayers, List.mem_mapIdx] at hl
    obtain ⟨k, hk, rfl⟩ := hl
    have hg := hD.1 k hk
    intro t ht
    simp only [hlen]
    simp only [gateLayer, List.mem_append, copyTerms, List.mem_map, List.mem_range] at ht
    rcases ht with ⟨c, hc, rfl⟩ | ht
    · simp; omega
    · revert hg ht; cases D.gates[k] with
      | const b => intro _ ht; cases b <;> simp [gateTerms] at ht; subst ht; simp; omega
      | not i => intro hg ht; simp [gateTerms] at ht; simp [Gate.WF] at hg; rcases ht with rfl | rfl <;> simp <;> omega
      | and i j => intro hg ht; simp [gateTerms] at ht; simp [Gate.WF] at hg; subst ht; simp; omega
      | or i j => intro hg ht; simp [gateTerms] at ht; simp [Gate.WF] at hg; rcases ht with rfl | rfl | rfl <;> simp <;> omega
  · intro t ht
    have ho := outs_len_le D hD
    simp only [outLayer, List.mem_cons, List.mem_map, List.mem_range] at ht
    rcases ht with rfl | ⟨u, hu, rfl⟩
    · refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> (try rw [hlen]) <;> omega
    · have : D.outs.getD u 0 < D.nIn + D.gates.length := by
        rw [List.getD_eq_getElem _ _ hu]; exact hD.2.1 _ (List.getElem_mem _)
      refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> (try rw [hlen]) <;> omega

theorem firstLayer_ok (v : ℕ) (hv : 2 * v + 2 ≤ L0 d) : StepOK d (1, firstLayer (L0 d) v) := by
  have hlen : len d 1 = 2 * L0 d := by simp [len]; ring
  intro t ht
  simp only [hlen]
  simp only [firstLayer, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at ht
  rcases ht with rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp <;> omega

theorem combAt_size (C : RTC) (hC : C.WF) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ C.p) : (C.combAt k).size ≤ C.size := by
  have hlen := hC.1
  have hmem : C.combAt k ∈ C.comb := by
    simp only [RTC.combAt]; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := Circuit.size) hmem)
  simp only [RTC.size]; omega

/-- The block of the node with index `N` at height `k`. -/
def nodeBlk (C : RTC) (k N : ℕ) : Vec := ew (C.nodeVal k (bitsBE (C.p - k) N))

/-- The levels `0, …, k` of the compiled tree. -/
def levs (d' : ℕ) (C : RTC) (k : ℕ) : List Step := (List.range (k + 1)).flatMap (lev d' C)

theorem iota_eq_ew (p : ℕ) (a : List Bool) (ha : a.length = p) : iota p a = ew a := by
  funext c; simp [iota, ew, ha]

/-- **Subtree semantics** (Lemma "compile", tree version): after the levels `0, …, k`, the subtree of
the node `(h, K)` holds the values of its descendants at height `k`. -/
theorem tree_eval (hd : 0 < d) (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (h K : ℕ) (hh : h ≤ C.p) :
    ∀ k ≤ h, Blocks (L0 d) (2 ^ (h - k)) (fun j => nodeBlk C k (K * 2 ^ (h - k) + j))
      (runS d (levs d C k) (inp d C.p K h))
  | 0, _ => by
    have hx : Blocks (L0 d) (2 ^ h) (fun j => ew (bitsBE C.p (K * 2 ^ h + j))) (inp d C.p K h) := by
      intro j hj c hc
      have hl : j * L0 d + c < len d h := by
        simp only [len]
        calc j * L0 d + c < j * L0 d + L0 d := by omega
          _ = (j + 1) * L0 d := by ring
          _ ≤ 2 ^ h * L0 d := Nat.mul_le_mul_right _ hj
          _ = L0 d * 2 ^ h := by ring
      simp only [inp, hl, if_true, idx_div hc, idx_mod hc]
      rw [iota_eq_ew _ _ (by simp [bitsBE_len])]
    have hleaf : C.leaf.nIn + C.leaf.gates.length + 2 ≤ L0 d := by
      have : C.leaf.size ≤ C.size := by simp [RTC.size]
      simp only [Circuit.size] at this; omega
    have := runS_blocks0 hd (circLayers C.leaf) (circLayers_ok C.leaf hC.2.1 hleaf) _ _ _ hx
    simp only [levs, Nat.zero_add, List.range_one, List.flatMap_singleton, lev, if_true, Nat.sub_zero]
    intro j hj c hc
    rw [this j hj c hc]
    simp only [nodeBlk, Nat.sub_zero, RTC.nodeVal]
    rw [circLayers_eval _ _ (by rw [bitsBE_len, hC.2.2.1])]
  | k + 1, hk => by
    have ih := tree_eval hd C hC hL h K hh k (by omega)
    have e1 : h - k = (h - (k + 1)) + 1 := by omega
    set n := h - (k + 1) with hn
    rw [e1, pow_succ, mul_comm (2 ^ n) 2] at ih
    have ih2 := blocks_pair (d := d) _ _ _ ih
    have hcs := combAt_size C hC (k + 1) (by omega) (by omega)
    have hwf := hC.2.2.2 (k + 1) (by omega) (by omega)
    have hw : C.width k = C.width (k + 1 - 1) := rfl
    have hnin : (C.combAt (k + 1)).nIn = 2 * C.width k := hwf.2
    have hv : 2 * C.width k + 2 ≤ L0 d := by
      simp only [Circuit.size] at hcs; omega
    have hlev : lev d C (k + 1) = (1, firstLayer (L0 d) (C.width k)) ::
        (circLayers (C.combAt (k + 1))).map (fun l => (0, l)) := by
      simp [lev]
    have hlevs : levs d C (k + 1) = levs d C k ++ lev d C (k + 1) := by
      simp [levs, List.range_succ, List.flatMap_append]
    rw [hlevs, runS_append, hlev, runS_cons]
    have h1 := bwS_blocks (d := d) (1, firstLayer (L0 d) (C.width k)) (firstLayer_ok _ hv) _ _ _ ih2 hd
    have hok := circLayers_ok (d := d) (C.combAt (k + 1)) hwf.1 (by simp only [Circuit.size] at hcs; omega)
    have h2 := runS_blocks0 hd _ hok _ _ _ h1
    intro j hj c hc
    rw [h2 j hj c hc]
    simp only [nodeBlk]
    have hpk : C.p - k = (C.p - (k + 1)) + 1 := by omega
    have ec0 : bitsBE (C.p - k) (K * (2 * 2 ^ n) + 2 * j) = bitsBE (C.p - (k + 1)) (K * 2 ^ n + j) ++ [false] := by
      rw [hpk, show K * (2 * 2 ^ n) + 2 * j = 2 * (K * 2 ^ n + j) + 0 by ring, bitsBE_snoc _ _ _ (by norm_num)]; rfl
    have ec1 : bitsBE (C.p - k) (K * (2 * 2 ^ n) + (2 * j + 1)) = bitsBE (C.p - (k + 1)) (K * 2 ^ n + j) ++ [true] := by
      rw [hpk, show K * (2 * 2 ^ n) + (2 * j + 1) = 2 * (K * 2 ^ n + j) + 1 by ring, bitsBE_snoc _ _ _ (by norm_num)]; rfl
    simp only [ec0, ec1]
    rw [show C.width k = (C.nodeVal k (bitsBE (C.p - (k + 1)) (K * 2 ^ n + j) ++ [false])).length from
      (nodeVal_len C k _).symm]
    rw [firstLayer_eval _ _ _ (by rw [nodeVal_len, nodeVal_len]) (by rw [nodeVal_len]; omega),
      circLayers_eval _ _ (by rw [List.length_append, nodeVal_len, nodeVal_len, hnin]; ring)]
    rfl

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_node -/
section

/-! # Corollary 6.16, part 11: node proofs (Lemma "node-records")

A node proof is a claimed output `y` and one layer proof `(T, L)` per step of the levels `0, …, h`
(step of level `k` merged `h − k` times). The verifier recomputes the commitment chain from the
input commitment `IC` and checks that it ends at `BaseCom(ew y)`. -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS

/-- A layer proof: the tables `T` and `L` (their values on the box). -/
structure LPf where
  T : ℕ → ℕ → ℕ → Mat
  L : ℕ → Mat

/-- Truncation of a matrix to the box `r × c`. -/
def trunc (r c : ℕ) (A : Mat) : Mat := fun i j => if i < r ∧ j < c then A i j else 0

section
variable (d : ℕ)

/-- The steps of the node at height `h`, each with its number of merges. -/
def levsM (C : RTC) (h : ℕ) : List (Step × ℕ) :=
  (List.range (h + 1)).flatMap (fun k => (lev d C k).map (fun s => (s, h - k)))

/-- Validity of a layer proof at input height `g`: entries bounded by `B` and zero off the box. -/
def ValidP (B g : ℕ) (π : LPf) : Prop :=
  (∀ r μ ν, Sup ((g + 1) * lB d) d (π.T r μ ν)) ∧ (∀ r, Sup ((g + 1) * lB d) d (π.L r)) ∧
  (∀ r μ ν i j, |π.T r μ ν i j| ≤ B) ∧ (∀ r i j, |π.L r i j| ≤ B)

/-- The chain verified by `NVer`, from input commitment `Cin` to output commitment `Cout`. -/
def chainOK (W V : Mat) (B : ℕ) : Mat → List (Step × ℕ) → List LPf → Mat → Prop
  | Cin, [], [], Cout => Cout = Cin
  | Cin, (s, m) :: ss, π :: πs, Cout =>
    ValidP d B (s.1 + m) π ∧
    Acc d W V (s.1 + m) Cin (hQ d W V s.1 (tauOf s.2) s.2.length m) π.T π.L ∧
    chainOK W V B (unvec d (derY d W V (s.1 + m) π.L)) ss πs Cout
  | _, _, _, _ => False

/-- **The node verifier** `NVer` for the node `(h, K)`. -/
def nver (W V : Mat) (B : ℕ) (C : RTC) (h K : ℕ) (y : List Bool) (πs : List LPf) : Prop :=
  y.length = C.width h ∧ chainOK d W V B (icom d W C.p K h) (levsM d C h) πs (bcom d W (ew y))

/-- The honest layer proofs along a chain. -/
def hprfs (W V : Mat) : List (Step × ℕ) → Vec → List LPf
  | [], _ => []
  | (s, m) :: ss, X =>
    let P := hP d W V s.1 (tauOf s.2) s.2.length m X
    ⟨fun r μ ν => trunc ((s.1 + m + 1) * lB d) d (P.T r μ ν), fun r => trunc ((s.1 + m + 1) * lB d) d (P.L r)⟩ ::
      hprfs W V ss (bwS d s X)

/-- Two layer proofs agree on the box. -/
def EqP (π π' : LPf) : Prop :=
  (∀ r < d * d, ∀ μ < d, ∀ ν < d, π.T r μ ν = π'.T r μ ν) ∧ (∀ r < d * d, π.L r = π'.L r)

/-- The honest intermediate vectors are bounded by `1` where they are read. -/
def ChainB : List (Step × ℕ) → Vec → Prop
  | [], _ => True
  | (s, m) :: ss, X => (∀ l < len d (s.1 + m), |X l| ≤ 1) ∧ ChainB ss (bwS d s X)

/-- Consecutive steps fit: the output height of a step is the input height of the next. -/
def ConsTo : ℕ → List (Step × ℕ) → ℕ → Prop
  | M, [], M' => M = M'
  | M, (s, m) :: ss, M' => s.1 + m = M ∧ ConsTo m ss M'

end

section
variable {d : ℕ}

theorem mm_trunc (k c : ℕ) (A B : Mat) (j : ℕ) (hj : j < c) (i : ℕ) :
    mm k A (trunc k c B) i j = mm k A B i j := by
  simp only [mm, trunc]; refine sum_congr rfl (fun l hl => ?_); rw [if_pos ⟨mem_range.1 hl, hj⟩]

theorem acc_trunc (hd : 0 < d) (W V : Mat) (g : ℕ) (Cin : Mat) (Q T : ℕ → ℕ → ℕ → Mat) (L : ℕ → Mat)
    (h : Acc d W V g Cin Q T L) :
    Acc d W V g Cin Q (fun r μ ν => trunc ((g + 1) * lB d) d (T r μ ν)) (fun r => trunc ((g + 1) * lB d) d (L r)) := by
  have hR : ∀ r, derR d W V g (fun r μ ν => trunc ((g + 1) * lB d) d (T r μ ν)) r = derR d W V g T r := by
    intro r; funext i j; simp only [derR]; split_ifs with hij
    · congr 1; rw [mm_sum_right, mm_sum_right]; simp only [Finset.sum_apply]
      exact sum_congr rfl (fun μ _ => mm_trunc _ _ _ _ _ hij.2 _)
    · rfl
  have hY : ∀ r, derY d W V g (fun r => trunc ((g + 1) * lB d) d (L r)) r = derY d W V g L r := by
    intro r; simp only [derY]; rw [mm_trunc _ _ _ _ _ hd _]
  intro r hr
  refine ⟨fun μ hμ ν hν i hi j hj => ?_, fun i hi j hj => ?_⟩
  · rw [mm_trunc _ _ _ _ _ hj, hR]; exact (h r hr).1 μ hμ ν hν i hi j hj
  · rw [mm_trunc _ _ _ _ _ hj, hR, hY]; exact (h r hr).2 i hi j hj

theorem kern_mono (W V : Mat) (B B' : ℕ) (h : B ≤ B') (hk : Kern d W V B) : Kern d W V B' := by
  obtain ⟨w, h1, h2, h3, h4⟩ := hk
  exact ⟨w, h1, h2, fun k => (h3 k).trans (by exact_mod_cast Nat.mul_le_mul_left _ h), h4⟩

theorem derY_eqP (W V : Mat) (g : ℕ) (π π' : LPf) (h : EqP d π π') :
    unvec d (derY d W V g π.L) = unvec d (derY d W V g π'.L) := by
  funext ρ ν; simp only [unvec]; split_ifs with hρν
  · simp only [derY]; rw [h.2 _ (by nlinarith)]
  · rfl

/-- **Uniqueness along a chain**: two accepted chains from the same input commitment either use
box-equal proofs (and then end at the same commitment) or give a short kernel vector. -/
theorem chain_unique (hd : 0 < d) (W V : Mat) (hV : Bin V) (B : ℕ) :
    ∀ (ss : List (Step × ℕ)) (Cin : Mat) (πs πs' : List LPf) (Cout Cout' : Mat),
      chainOK d W V B Cin ss πs Cout → chainOK d W V B Cin ss πs' Cout' →
      (List.Forall₂ (EqP d) πs πs' → Cout = Cout') ∧ (¬ List.Forall₂ (EqP d) πs πs' → Kern d W V (2 * B))
  | [], Cin, [], [], Cout, Cout', h1, h2 => by
    simp only [chainOK] at h1 h2; subst h1 h2; exact ⟨fun _ => rfl, fun h => absurd List.Forall₂.nil h⟩
  | [], _, _ :: _, _, _, _, h1, _ => by simp [chainOK] at h1
  | [], _, [], _ :: _, _, _, _, h2 => by simp [chainOK] at h2
  | _ :: _, _, [], _, _, _, h1, _ => by simp [chainOK] at h1
  | _ :: _, _, _ :: _, [], _, _, _, h2 => by simp [chainOK] at h2
  | (s, m) :: ss, Cin, π :: πs, π' :: πs', Cout, Cout', h1, h2 => by
    obtain ⟨v1, a1, c1⟩ := h1
    obtain ⟨v2, a2, c2⟩ := h2
    by_cases he : EqP d π π'
    · rw [derY_eqP W V _ π π' he] at c1
      obtain ⟨ih1, ih2⟩ := chain_unique hd W V hV B ss _ πs πs' Cout Cout' c1 c2
      refine ⟨fun hf => ih1 (List.forall₂_cons.1 hf).2, fun hf => ih2 (fun hf' => hf (List.Forall₂.cons he hf'))⟩
    · have hk : Kern d W V (2 * B) := by
        refine acc_unique hd W V hV B _ Cin _ π.T π'.T π.L π'.L a1 a2 v1.1 v2.1 v1.2.1 v2.2.1 v1.2.2.1 v2.2.2.1
          v1.2.2.2 v2.2.2.2 ?_
        by_contra hc; push_neg at hc
        exact he ⟨fun r hr μ hμ ν hν => hc.1 r hr μ hμ ν hν, fun r hr => hc.2 r hr⟩
      exact ⟨fun hf => absurd (List.forall₂_cons.1 hf).1 he, fun _ => hk⟩

theorem ew_ne (y y' : List Bool) (hl : y.length = y'.length) (hne : y ≠ y') :
    ∃ l, l ≤ y.length ∧ ew y l ≠ ew y' l := by
  by_contra hc; push_neg at hc
  apply hne
  refine List.ext_getElem hl (fun i h1 h2 => ?_)
  have := hc (i + 1) (by omega)
  rw [ew_succ, ew_succ, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  revert this; cases y[i] <;> cases y'[i] <;> simp

/-- **Uniqueness of node proofs** (Lemma "node-records", uniqueness). -/
theorem node_unique (hd : 0 < d) (W V : Mat) (hV : Bin V) (B : ℕ) (hB : 1 ≤ B) (C : RTC) (h K : ℕ)
    (hw : C.width h < L0 d) (y y' : List Bool) (πs πs' : List LPf)
    (h1 : nver d W V B C h K y πs) (h2 : nver d W V B C h K y' πs')
    (hne : y ≠ y' ∨ ¬ List.Forall₂ (EqP d) πs πs') : Kern d W V (2 * B) := by
  obtain ⟨u1, u2⟩ := chain_unique hd W V hV B _ _ πs πs' _ _ h1.2 h2.2
  by_cases hf : List.Forall₂ (EqP d) πs πs'
  · have heq := u1 hf
    have hy : y ≠ y' := hne.resolve_right (fun h => h hf)
    obtain ⟨l, hl, hne'⟩ := ew_ne y y' (by rw [h1.1, h2.1]) hy
    refine kern_mono W V 1 _ (by omega) (kern_of_bcom hd W V 1 (ew y) (ew y') heq ⟨l, by rw [h1.1] at hl; omega, hne'⟩
      (fun l => ?_))
    simp only [ew]; split_ifs <;> simp
  · exact u2 hf

theorem derY_trunc (hd : 0 < d) (W V : Mat) (g : ℕ) (L : ℕ → Mat) (r : ℕ) :
    derY d W V g (fun r => trunc ((g + 1) * lB d) d (L r)) r = derY d W V g L r := by
  simp only [derY]; rw [mm_trunc _ _ _ _ _ hd _]

theorem mem_tauOf (ts : List Term) (k : ℕ) (hk : k < ts.length) : tauOf ts k ∈ ts := by
  simp only [tauOf]; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _

/-- **Completeness along a chain** (Lemma "node-records", completeness), given the honest entry
bound `hHB`. -/
theorem chain_complete (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (hV : Sup d (mC d) V) (B : ℕ) :
    ∀ (ss : List (Step × ℕ)) (M : ℕ) (X : Vec), ConsTo M ss 0 → (∀ s ∈ ss, StepOK d s.1) → ChainB d ss X →
      (∀ (s : Step) (m : ℕ), (s, m) ∈ ss → ∀ X : Vec, (∀ l < len d (s.1 + m), |X l| ≤ 1) →
        (∀ r μ ν, ∀ i < (s.1 + m + 1) * lB d, ∀ j < d, |(hP d W V s.1 (tauOf s.2) s.2.length m X).T r μ ν i j| ≤ B) ∧
        (∀ r, ∀ i < (s.1 + m + 1) * lB d, ∀ j < d, |(hP d W V s.1 (tauOf s.2) s.2.length m X).L r i j| ≤ B)) →
      chainOK d W V B (com d W M X) ss (hprfs d W V ss X) (com d W 0 (runS d (ss.map Prod.fst) X))
  | [], M, X, hc, _, _, _ => by
    simp only [ConsTo] at hc; subst hc; rfl
  | (s, m) :: ss, M, X, hc, hok, hb, hHB => by
    obtain ⟨hM, hc'⟩ := hc
    subst hM
    have hs := hok (s, m) (by simp)
    have hτ : ∀ k < s.2.length, (tauOf s.2 k).1 < len d s.1 ∧ (tauOf s.2 k).2.1 < len d s.1 :=
      fun k hk => ⟨(hs _ (mem_tauOf _ k hk)).1, (hs _ (mem_tauOf _ k hk)).2.1⟩
    obtain ⟨hI, hy⟩ := hP_inv hd W V hW hV s.1 (tauOf s.2) s.2.length hτ m X
    have hacc := acc_trunc hd W V _ _ _ _ _ (inv_acc hd W V _ _ _ _ _ _ _ hI (hP_R_sup V W hV _ _ _ m X))
    rw [hP_Q] at hacc
    have hbd := hHB s m (by simp) X hb.1
    refine ⟨⟨fun r μ ν i j hij => ?_, fun r i j hij => ?_, fun r μ ν i j => ?_, fun r i j => ?_⟩, hacc, ?_⟩
    · simp only [trunc]; rw [if_neg (by omega)]
    · simp only [trunc]; rw [if_neg (by omega)]
    · simp only [trunc]; split_ifs with hij
      · exact hbd.1 r μ ν i hij.1 j hij.2
      · simp
    · simp only [trunc]; split_ifs with hij
      · exact hbd.2 r i hij.1 j hij.2
      · simp
    · have hnext : unvec d (derY d W V (s.1 + m) (fun r => trunc ((s.1 + m + 1) * lB d) d
          ((hP d W V s.1 (tauOf s.2) s.2.length m X).L r))) = com d W m (bwS d s X) := by
        rw [show unvec d (derY d W V (s.1 + m) (fun r => trunc ((s.1 + m + 1) * lB d) d
            ((hP d W V s.1 (tauOf s.2) s.2.length m X).L r))) =
            unvec d (vecM d (com d W m (bw d s.1 (tauOf s.2) s.2.length X))) by
          funext ρ ν; simp only [unvec]; split_ifs with hρν
          · rw [derY_trunc hd, inv_derY hd W V _ _ _ _ _ _ _ hI _ (by nlinarith), hy _ (by nlinarith)]
          · rfl]
        rw [unvec_vecM _ (com_sup hd W hW m _)]; rfl
      rw [hnext]
      exact chain_complete hd W V hW hV B ss m (bwS d s X) hc' (fun s' hs' => hok s' (by simp [hs'])) hb.2
        (fun s' m' h' => hHB s' m' (List.mem_cons_of_mem _ h'))

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_nodec -/
section

/-! # Corollary 6.16, part 12: completeness of node proofs -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile

section
variable {d : ℕ}

theorem ew_abs (ws : List Bool) (c : ℕ) : |ew ws c| ≤ 1 := by
  simp only [ew]; split_ifs <;> simp

theorem blocks_abs (bl n : ℕ) (F : ℕ → List Bool) (X : Vec) (hX : Blocks bl n (fun j => ew (F j)) X) :
    ∀ l < n * bl, |X l| ≤ 1 := by
  intro l hl
  have hbl : 0 < bl := by rcases Nat.eq_zero_or_pos bl with h | h <;> simp_all
  have h1 : l / bl < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have := hX (l / bl) h1 (l % bl) (Nat.mod_lt _ hbl)
  rw [Nat.div_add_mod'] at this; rw [this]; exact ew_abs _ _

theorem chainB_append (A B : List (Step × ℕ)) (X : Vec) (hA : ChainB d A X)
    (hB : ChainB d B (runS d (A.map Prod.fst) X)) : ChainB d (A ++ B) X := by
  induction A generalizing X with
  | nil => exact hB
  | cons sm A ih =>
    obtain ⟨s, m⟩ := sm
    exact ⟨hA.1, ih _ hA.2 hB⟩

theorem consTo_append (A B : List (Step × ℕ)) (M M' M'' : ℕ) (hA : ConsTo M A M') (hB : ConsTo M' B M'') :
    ConsTo M (A ++ B) M'' := by
  induction A generalizing M with
  | nil => simp only [ConsTo] at hA; subst hA; exact hB
  | cons sm A ih => obtain ⟨s, m⟩ := sm; exact ⟨hA.1, ih _ hA.2⟩

theorem len_eq (m : ℕ) : len d m = 2 ^ m * L0 d := by simp [len]; ring

/-- Gate layers: bounded inputs, and the blocks evolve by `run`. -/
theorem chainB_gates (hd : 0 < d) (m : ℕ) : ∀ (gs : List Gate) (n : ℕ) (F : ℕ → List Bool) (X : Vec),
    (∀ j, (F j).length = n) → (∀ l ∈ gateLayers n gs, StepOK d (0, l)) →
    Blocks (L0 d) (2 ^ m) (fun j => ew (F j)) X →
    ChainB d ((gateLayers n gs).map (fun l => ((0, l), m))) X ∧
      Blocks (L0 d) (2 ^ m) (fun j => ew (run gs (F j))) (runS d (gateLayers n gs |>.map (fun l => (0, l))) X)
  | [], n, F, X, _, _, hX => ⟨trivial, hX⟩
  | g :: gs, n, F, X, hF, hok, hX => by
    have e : gateLayers n (g :: gs) = gateLayer n g :: gateLayers (n + 1) gs := by
      simp only [gateLayers, List.mapIdx_cons, add_zero]
      congr 1; congr 1; funext k h; congr 1; ring
    rw [e] at hok ⊢
    have h1 := bwS_blocks (d := d) (0, gateLayer n g) (hok _ (by simp)) _ _ X (by simpa [len] using hX) hd
    have h1' : Blocks (L0 d) (2 ^ m) (fun j => ew (F j ++ [g.value (F j)])) (bwS d (0, gateLayer n g) X) := by
      intro j hj c hc; rw [h1 j hj c hc]; dsimp only; rw [← hF j, gateLayer_eval]
    obtain ⟨ih1, ih2⟩ := chainB_gates hd m gs (n + 1) (fun j => F j ++ [g.value (F j)]) _
      (fun j => by simp [hF j]) (fun l hl => hok l (by simp [hl])) h1'
    refine ⟨⟨fun l hl => blocks_abs _ _ _ X hX l (by rw [len_eq] at hl; simpa using hl), ih1⟩, ?_⟩
    rw [List.map_cons, runS_cons]
    simpa [run] using ih2

/-- A circuit level: bounded inputs and the blocks evolve by `eval`. -/
theorem chainB_circ (hd : 0 < d) (m : ℕ) (D : Circuit) (F : ℕ → List Bool) (X : Vec)
    (hF : ∀ j, (F j).length = D.nIn) (hok : ∀ l ∈ circLayers D, StepOK d (0, l))
    (hX : Blocks (L0 d) (2 ^ m) (fun j => ew (F j)) X) :
    ChainB d ((circLayers D).map (fun l => ((0, l), m))) X := by
  rw [circLayers, List.map_append]
  obtain ⟨h1, h2⟩ := chainB_gates hd m D.gates D.nIn F X hF (fun l hl => hok l (by simp [circLayers, hl])) hX
  refine chainB_append _ _ _ h1 ?_
  rw [List.map_map]
  have : (Prod.fst ∘ fun l => ((0, l), m)) = fun l : List Term => ((0 : ℕ), l) := rfl
  rw [this]
  exact ⟨fun l hl => blocks_abs _ _ _ _ h2 l (by rw [len_eq] at hl; simpa using hl), trivial⟩

/-- The steps of levels `0, …, k` for a node at height `h`. -/
def levsMk (d' : ℕ) (C : RTC) (h k : ℕ) : List (Step × ℕ) :=
  (List.range (k + 1)).flatMap (fun k' => (lev d' C k').map (fun s => (s, h - k')))

theorem levsMk_fst (C : RTC) (h k : ℕ) : (levsMk d C h k).map Prod.fst = levs d C k := by
  simp [levsMk, levs, List.map_flatMap, List.map_map, Function.comp_def]

theorem inp_blocks (h K p : ℕ) :
    Blocks (L0 d) (2 ^ h) (fun j => ew (bitsBE p (K * 2 ^ h + j))) (inp d p K h) := by
  intro j hj c hc
  have hl : j * L0 d + c < len d h := by
    simp only [len]
    calc j * L0 d + c < j * L0 d + L0 d := by omega
      _ = (j + 1) * L0 d := by ring
      _ ≤ 2 ^ h * L0 d := Nat.mul_le_mul_right _ hj
      _ = L0 d * 2 ^ h := by ring
  simp only [inp, hl, if_true, idx_div hc, idx_mod hc]
  rw [iota_eq_ew _ _ (by simp [bitsBE_len])]

theorem consTo_zero (m : ℕ) (ls : List (List Term)) :
    ConsTo m (ls.map (fun l => ((0, l), m))) m := by
  induction ls with
  | nil => rfl
  | cons l ls ih => exact ⟨by simp, ih⟩

/-- Bookkeeping for the node chain: the steps fit, are in range, and read bounded vectors. -/
theorem node_chain (hd : 0 < d) (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (h K : ℕ) (hh : h ≤ C.p) :
    ∀ k ≤ h, ConsTo h (levsMk d C h k) (h - k) ∧ (∀ s ∈ levsMk d C h k, StepOK d s.1) ∧
      ChainB d (levsMk d C h k) (inp d C.p K h)
  | 0, _ => by
    have hleaf : C.leaf.nIn + C.leaf.gates.length + 2 ≤ L0 d := by
      have : C.leaf.size ≤ C.size := by simp [RTC.size]
      simp only [Circuit.size] at this; omega
    have hok := circLayers_ok (d := d) C.leaf hC.2.1 hleaf
    have e : levsMk d C h 0 = (circLayers C.leaf).map (fun l => ((0, l), h)) := by
      simp [levsMk, lev, List.map_map, Function.comp_def]
    rw [e]
    refine ⟨by simpa using consTo_zero h (circLayers C.leaf), fun s hs => ?_, ?_⟩
    · simp only [List.mem_map] at hs; obtain ⟨l, hl, rfl⟩ := hs; exact hok l hl
    · exact chainB_circ hd h C.leaf _ _ (fun j => by rw [bitsBE_len, hC.2.2.1]) hok (inp_blocks h K C.p)
  | k + 1, hk => by
    obtain ⟨c1, o1, b1⟩ := node_chain hd C hC hL h K hh k (by omega)
    have hcs := combAt_size C hC (k + 1) (by omega) (by omega)
    have hwf := hC.2.2.2 (k + 1) (by omega) (by omega)
    have hnin : (C.combAt (k + 1)).nIn = 2 * C.width k := hwf.2
    have hv : 2 * C.width k + 2 ≤ L0 d := by simp only [Circuit.size] at hcs; omega
    have hok := circLayers_ok (d := d) (C.combAt (k + 1)) hwf.1 (by simp only [Circuit.size] at hcs; omega)
    have hlev : (lev d C (k + 1)).map (fun s => (s, h - (k + 1))) =
        ((1, firstLayer (L0 d) (C.width k)), h - (k + 1)) ::
          (circLayers (C.combAt (k + 1))).map (fun l => ((0, l), h - (k + 1))) := by
      simp [lev, List.map_map, Function.comp_def]
    have e : levsMk d C h (k + 1) = levsMk d C h k ++ (lev d C (k + 1)).map (fun s => (s, h - (k + 1))) := by
      simp [levsMk, List.range_succ, List.flatMap_append]
    rw [e, hlev]
    refine ⟨consTo_append _ _ _ _ _ c1 ⟨by omega, consTo_zero _ _⟩, fun s hs => ?_, chainB_append _ _ _ b1 ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_map] at hs
      rcases hs with hs | rfl | ⟨l, hl, rfl⟩
      · exact o1 s hs
      · exact firstLayer_ok _ hv
      · exact hok l hl
    · rw [levsMk_fst]
      have te := tree_eval hd C hC hL h K hh k (by omega)
      set n := h - (k + 1) with hn
      have e1 : h - k = n + 1 := by omega
      rw [e1, pow_succ, mul_comm (2 ^ n) 2] at te
      refine ⟨fun l hl => ?_, ?_⟩
      · refine blocks_abs _ _ (fun j => C.nodeVal k (bitsBE (C.p - k) (K * (2 * 2 ^ n) + j))) _ te l ?_
        rw [len_eq] at hl; simp only [Nat.add_comm 1 n, pow_succ] at hl; linarith
      · have ih2 := blocks_pair (d := d) _ _ _ te
        have h1 := bwS_blocks (d := d) (1, firstLayer (L0 d) (C.width k)) (firstLayer_ok _ hv) _ _ _ ih2 hd
        refine chainB_circ hd n (C.combAt (k + 1))
          (fun j => C.nodeVal k (bitsBE (C.p - k) (K * (2 * 2 ^ n) + 2 * j)) ++
            C.nodeVal k (bitsBE (C.p - k) (K * (2 * 2 ^ n) + (2 * j + 1)))) _
          (fun j => by rw [List.length_append, nodeVal_len, nodeVal_len, hnin]; ring) hok ?_
        intro j hj c hc
        rw [h1 j hj c hc]; dsimp only [nodeBlk]
        rw [show C.width k = (C.nodeVal k (bitsBE (C.p - k) (K * (2 * 2 ^ n) + 2 * j))).length from
          (nodeVal_len C k _).symm, firstLayer_eval _ _ _ (by rw [nodeVal_len, nodeVal_len]) (by rw [nodeVal_len]; omega)]

/-- **Completeness of node proofs** (Lemma "node-records", completeness): the honest node proof is
accepted, given the honest entry bound. -/
theorem node_complete (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (hV : Sup d (mC d) V) (B : ℕ)
    (C : RTC) (h K : ℕ)
    (hHB : ∀ (s : Step) (m : ℕ), (s, m) ∈ levsM d C h → ∀ X : Vec, (∀ l < len d (s.1 + m), |X l| ≤ 1) →
      (∀ r μ ν, ∀ i < (s.1 + m + 1) * lB d, ∀ j < d, |(hP d W V s.1 (tauOf s.2) s.2.length m X).T r μ ν i j| ≤ B) ∧
      (∀ r, ∀ i < (s.1 + m + 1) * lB d, ∀ j < d, |(hP d W V s.1 (tauOf s.2) s.2.length m X).L r i j| ≤ B))
    (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (hh : h ≤ C.p) :
    nver d W V B C h K (C.nodeVal h (bitsBE (C.p - h) K)) (hprfs d W V (levsM d C h) (inp d C.p K h)) := by
  refine ⟨nodeVal_len C h _, ?_⟩
  obtain ⟨c1, o1, b1⟩ := node_chain hd C hC hL h K hh h le_rfl
  have hlm : levsM d C h = levsMk d C h h := rfl
  rw [Nat.sub_self] at c1
  have hp : C.p < L0 d := by
    have : C.leaf.size ≤ C.size := by simp [RTC.size]
    simp only [Circuit.size] at this; rw [← hC.2.2.1]; omega
  rw [← icom_eq hd W C.p K h hp, hlm]
  have := chain_complete hd W V hW hV B _ h _ c1 o1 b1 (by rw [← hlm]; exact hHB)
  convert this using 1
  rw [levsMk_fst]
  have te := tree_eval hd C hC hL h K hh h le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one] at te
  simp only [com]
  exact bcom_congr hd W _ _ (fun l hl => by
    have := te 0 (by norm_num) l hl; simp only [zero_mul, zero_add, add_zero] at this; rw [this]; rfl)

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_norm -/
section

/-! # Corollary 6.16, part 13: honest norms (Lemmas "norms", "summary-norms")

Entry bounds on boxes. With `Φ := 4 (K+1) L0 d⁶ m³`, the honest proof for `2^m` copies of a layer
with `K` terms (coefficients in `[−1, 1]`) on a `{0,±1}`-bounded input of height `g = a + m`
(`a ≤ 1`) has entries at most `Φ^{2g+m+4}`. -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS

/-- Entries of `A` on the box `r × c` are bounded by `X`. -/
def BB (r c : ℕ) (A : Mat) (X : ℕ) : Prop := ∀ i < r, ∀ j < c, |A i j| ≤ X

section
variable {d : ℕ}

theorem bb_mono {r c : ℕ} {A : Mat} {X Y : ℕ} (h : X ≤ Y) (hA : BB r c A X) : BB r c A Y :=
  fun i hi j hj => (hA i hi j hj).trans (by exact_mod_cast h)

theorem bb_mm {r k c : ℕ} {A B : Mat} {X Y : ℕ} (hA : BB r k A X) (hB : BB k c B Y) :
    BB r c (mm k A B) (k * X * Y) := by
  intro i hi j hj
  simp only [mm]
  calc |∑ l ∈ range k, A i l * B l j| ≤ ∑ l ∈ range k, |A i l * B l j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ range k, ((X * Y : ℕ) : ℤ) := by
      refine sum_le_sum (fun l hl => ?_); rw [abs_mul]; push_cast
      exact mul_le_mul (hA i hi l (mem_range.1 hl)) (hB l (mem_range.1 hl) j hj) (abs_nonneg _) (by positivity)
    _ = ((k * X * Y : ℕ) : ℤ) := by simp; ring

theorem bb_sum {ι : Type*} (s : Finset ι) {r c : ℕ} (f : ι → Mat) {X : ℕ} (h : ∀ x ∈ s, BB r c (f x) X) :
    BB r c (∑ x ∈ s, f x) (s.card * X) := by
  intro i hi j hj
  simp only [Finset.sum_apply]
  calc |∑ x ∈ s, f x i j| ≤ ∑ x ∈ s, |f x i j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ s, (X : ℤ) := sum_le_sum (fun x hx => h x hx i hi j hj)
    _ = ((s.card * X : ℕ) : ℤ) := by simp

theorem bb_sm {r c : ℕ} {a : ℤ} {A : Mat} {X Y : ℕ} (ha : |a| ≤ Y) (hA : BB r c A X) : BB r c (sm a A) (Y * X) := by
  intro i hi j hj; simp only [sm, abs_mul]; push_cast
  exact mul_le_mul ha (hA i hi j hj) (abs_nonneg _) (by positivity)

theorem bb_vst {r1 r2 c : ℕ} {A B : Mat} {X : ℕ} (hA : BB r1 c A X) (hB : BB r2 c B X) :
    BB (r1 + r2) c (vst r1 A B) X := by
  intro i hi j hj; simp only [vst]; split_ifs with h
  · exact hA i h j hj
  · exact hB _ (by omega) j hj

theorem bb_hst {r c1 c2 : ℕ} {A B : Mat} {X : ℕ} (hA : BB r c1 A X) (hB : BB r c2 B X) :
    BB r (c1 + c2) (hst c1 A B) X := by
  intro i hi j hj; simp only [hst]; split_ifs with h
  · exact hA i hi j h
  · exact hB i hi _ (by omega)

theorem bb_ev {r c : ℕ} (F : ℕ → ℕ → Mat) (M : Mat) {X Y : ℕ} (hF : ∀ μ < d, ∀ ν < d, BB r c (F μ ν) X)
    (hM : ∀ μ < d, ∀ ν < d, |M μ ν| ≤ Y) : BB r c (ev d F M) (d * (d * (Y * X))) := by
  unfold ev
  have := bb_sum (range d) (fun μ => ∑ ν ∈ range d, sm (M μ ν) (F μ ν)) (X := d * (Y * X)) (fun μ hμ => by
    have := bb_sum (range d) (fun ν => sm (M μ ν) (F μ ν)) (X := Y * X)
      (fun ν hν => bb_sm (hM μ (mem_range.1 hμ) ν (mem_range.1 hν)) (hF μ (mem_range.1 hμ) ν (mem_range.1 hν)))
    rwa [card_range] at this)
  rwa [card_range] at this

theorem bb_cb {r n : ℕ} {A : Mat} {X : ℕ} (hA : BB r (n * d) A X) (i : ℕ) (hi : i < n) : BB r d (cb d A i) X := by
  intro p hp c hc; simp only [cb, hc, if_true]
  exact hA p hp _ (by
    calc i * d + c < i * d + d := by omega
      _ = (i + 1) * d := by ring
      _ ≤ n * d := Nat.mul_le_mul_right _ hi)

theorem bb_bin {r c : ℕ} {V : Mat} (hV : Bin V) : BB r c V 1 := by
  intro i _ j _; rcases hV i j with h | h <;> simp [h]

theorem bb_Jb (b : ℕ) {r c : ℕ} : BB r c (Jb d b) 1 := by
  intro i _ j _; simp only [Jb]; split_ifs <;> simp

theorem bb_E (μ ν : ℕ) {r c : ℕ} : BB r c (E μ ν) 1 := by
  intro i _ j _; simp only [E]; split_ifs <;> simp

theorem bb_Hb {V : Mat} (hV : Bin V) (b : ℕ) : BB d d (Hb d V b) (mC d) := by
  have := bb_mm (r := d) (k := mC d) (c := d) (bb_bin hV) (bb_Jb (d := d) b)
  simpa [Hb] using this

theorem bb_vbar {V : Mat} (hV : Bin V) : ∀ g, BB d (len d g * d) (vbar d V g) ((d * mC d) ^ g)
  | 0 => by simpa [vbar, len, mC] using bb_bin (r := d) (c := L0 d * d) hV
  | g + 1 => by
    simp only [vbar]
    rw [show len d (g + 1) * d = len d g * d + len d g * d by rw [len_succ]; ring]
    have h := bb_mm (bb_Hb (d := d) hV 0) (bb_vbar hV g)
    have h' := bb_mm (bb_Hb (d := d) hV 1) (bb_vbar hV g)
    refine bb_hst (bb_mono ?_ h) (bb_mono ?_ h') <;> rw [pow_succ] <;> nlinarith [Nat.zero_le ((d * mC d) ^ g)]

theorem bb_bcom (hd : 0 < d) {W : Mat} (hW : Bin W) (x : Vec) (X : ℕ) (hx : ∀ l < L0 d, |x l| ≤ X) :
    BB d d (bcom d W x) (L0 d * X) := by
  intro i _ j _
  rw [bcom_apply hd]; split_ifs
  · calc |∑ l ∈ range (L0 d), W i (l * d + j) * x l| ≤ ∑ l ∈ range (L0 d), |W i (l * d + j) * x l| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ range (L0 d), (X : ℤ) := by
        refine sum_le_sum (fun l hl => ?_); rw [abs_mul]
        rcases hW i (l * d + j) with h | h <;> rw [h] <;> simp [hx l (mem_range.1 hl)]
      _ = ((L0 d * X : ℕ) : ℤ) := by simp

theorem vecM_hst_abs (C0 C1 : Mat) (X : ℕ) (h0 : BB d d C0 X) (h1 : BB d d C1 X) (hd : 0 < d) :
    ∀ l < L0 d, |vecM d (hst d C0 C1) l| ≤ X := by
  intro l hl
  have := bb_hst h0 h1 (l % d) (Nat.mod_lt _ hd) (l / d) (Nat.div_lt_of_lt_mul (by unfold L0 at hl; nlinarith))
  simpa [vecM] using this

theorem bb_com (hd : 0 < d) {W : Mat} (hW : Bin W) : ∀ g (x : Vec), (∀ l < len d g, |x l| ≤ 1) →
    BB d d (com d W g x) (L0 d ^ (g + 1))
  | 0, x, hx => by simpa [com] using bb_bcom hd hW x 1 (by simpa [len] using hx)
  | g + 1, x, hx => by
    simp only [com, node]
    have h0 := bb_com hd hW g x (fun l hl => hx l (by rw [len_succ]; omega))
    have h1 := bb_com hd hW g (vsh (len d g) x) (fun l hl => hx _ (by rw [len_succ]; omega))
    have := bb_bcom hd hW _ _ (vecM_hst_abs _ _ _ h0 h1 hd)
    rwa [← pow_succ'] at this

theorem bb_zb {x : Vec} {X : ℕ} (hd : 0 < d) (hx : ∀ l < L0 d, |x l| ≤ X) : BB (lB d) (mC d) (zb d x) X := by
  intro i hi j _; simp only [zb]; split_ifs
  · exact hx _ (Nat.div_lt_of_lt_mul (by rw [lB_eq] at hi; rwa [mul_comm]))
  · simp

theorem bb_wt (hd : 0 < d) {W : Mat} (hW : Bin W) (o r : ℕ) : |wt d W o r| ≤ L0 d := by
  simp only [wt, vecM]
  by_cases h : r / d < d
  · have := bb_bcom hd hW (unit o) 1 (fun l _ => by simp only [unit]; split_ifs <;> simp) (r % d) (Nat.mod_lt _ hd) (r / d) h
    simpa using this
  · rw [bcom_apply hd, if_neg h]; simp

/-- Bound on the opening at heights `0` and `1`. -/
theorem bb_zop (hd : 0 < d) {W V : Mat} (hW : Bin W) (hV : Bin V) (a : ℕ) (ha : a ≤ 1) (x : Vec)
    (hx : ∀ l < len d a, |x l| ≤ 1) : BB ((a + 1) * lB d) (len d a * d) (zop d W V a x) (d * (mC d * L0 d)) := by
  have hm := mC_pos hd
  have hL := L0_pos hd
  interval_cases a
  · simp only [zop, zero_add, one_mul, len, pow_zero, mul_one, ← mC_eq]
    refine bb_mono ?_ (bb_zb hd (fun l hl => hx l (by simpa [len] using hl)))
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  · simp only [zop]
    rw [show (1 + 1) * lB d = lB d + lB d by ring, show len d 1 * d = len d 0 * d + len d 0 * d by simp [len]; ring]
    have h0 := bb_com hd hW 0 x (fun l hl => hx l (by simp [len] at hl ⊢; omega))
    have h1 := bb_com hd hW 0 (vsh (len d 0) x) (fun l hl => hx _ (by simp [len] at hl ⊢; omega))
    have hu := bb_zb hd (vecM_hst_abs _ _ _ h0 h1 hd)
    have htop : ∀ b, BB (lB d) (len d 0 * d) (mm d (mm (mC d) (zb d (vecM d (hst d (com d W 0 x)
        (com d W 0 (vsh (len d 0) x))))) (Jb d b)) (vbar d V 0)) (d * (mC d * L0 d)) := by
      intro b
      have := bb_mm (bb_mm hu (bb_Jb (d := d) (r := mC d) (c := d) b)) (bb_vbar (d := d) hV 0)
      refine bb_mono (by simp) this
    have hl0 : len d 0 * d = mC d := by simp [len, mC]
    refine bb_vst (bb_hst (htop 0) (htop 1)) (bb_hst ?_ ?_) <;> rw [hl0]
    · refine bb_mono ?_ (bb_zb (x := x) hd (fun l hl => hx l (by simp [len] at hl ⊢; omega)))
      simpa [len, mC] using Nat.one_le_iff_ne_zero.2 (by positivity)
    · refine bb_mono ?_ (bb_zb (x := vsh (len d 0) x) hd (fun l hl => hx _ (by simp [len] at hl ⊢; omega)))
      simpa [len, mC] using Nat.one_le_iff_ne_zero.2 (by positivity)

/-- The basic size `S = 4 (K+1) L0 d m` and the growth factor `Φ = S⁹`. -/
def Sz (d K : ℕ) : ℕ := 4 * (K + 1) * L0 d * d * mC d

theorem Sz_facts (hd : 0 < d) (K : ℕ) :
    2 ≤ Sz d K ∧ d ≤ Sz d K ∧ mC d ≤ Sz d K ∧ L0 d ≤ Sz d K ∧ K ≤ Sz d K ∧ 1 ≤ Sz d K := by
  have hm := mC_pos hd
  have hL := L0_pos hd
  unfold Sz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (show 4 ≤ 4 * (K + 1) by omega) (show 1 ≤ L0 d by omega)) (show 1 ≤ d by omega)) (show 1 ≤ mC d by omega),
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show K + 1 ≤ 4 * (K + 1) by omega) (show 1 ≤ L0 d by omega))
      (show 1 ≤ d by omega)) (show 1 ≤ mC d by omega),
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 4 * (K + 1) by omega) (le_refl (L0 d)))
      (show 1 ≤ d by omega)) (show 1 ≤ mC d by omega),
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 4 * (K + 1) by omega) (show 1 ≤ L0 d by omega))
      (le_refl d)) (show 1 ≤ mC d by omega),
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 4 * (K + 1) by omega) (show 1 ≤ L0 d by omega))
      (show 1 ≤ d by omega)) (le_refl (mC d))]

theorem pow_le_pow' {S : ℕ} (hS : 1 ≤ S) {a b : ℕ} (h : a ≤ b) : S ^ a ≤ S ^ b := Nat.pow_le_pow_right hS h

theorem bb_abs_mul {a b : ℤ} {A B : ℕ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ ((A * B : ℕ) : ℤ) := by
  rw [abs_mul]; push_cast; exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

theorem Nc_abs {W : Mat} (hW : Bin W) (b r r' : ℕ) : |Nc d W b r r'| ≤ 1 := by
  simp only [Nc]; rcases hW (r % d) ((b * (d * d) + r') * d + r / d) with h | h <;> rw [h] <;> simp

/-- **Honest norms** (Lemma "summary-norms"). -/
theorem hP_bound (hd : 0 < d) (W V : Mat) (hW : Bin W) (hV : Bin V) (a : ℕ) (ha : a ≤ 1) (τ : ℕ → Term) (K : ℕ)
    (hτ : ∀ k < K, (τ k).1 < len d a ∧ (τ k).2.1 < len d a ∧ |(τ k).2.2.2| ≤ 1) :
    ∀ m (x : Vec), (∀ l < len d (a + m), |x l| ≤ 1) →
      (∀ r μ ν, BB d d ((hP d W V a τ K m x).Q r μ ν) ((Sz d K ^ 9) ^ (m + 1))) ∧
      (∀ r, BB d d ((hP d W V a τ K m x).R r) ((Sz d K ^ 9) ^ (m + 1))) ∧
      (∀ r μ ν, BB ((a + m + 1) * lB d) d ((hP d W V a τ K m x).T r μ ν) ((Sz d K ^ 9) ^ (2 * (a + m) + m + 1))) ∧
      (∀ r, BB ((a + m + 1) * lB d) d ((hP d W V a τ K m x).L r) ((Sz d K ^ 9) ^ (2 * (a + m) + m + 1))) := by
  obtain ⟨hS2, hSd, hSm, hSL, hSK, hS1⟩ := Sz_facts hd K
  set S := Sz d K with hSdef
  set m0 := mC d
  have hP1 : 1 ≤ S ^ 9 := Nat.one_le_pow _ _ (by omega)
  have hSP : S ≤ S ^ 9 := by calc S = S ^ 1 := (pow_one S).symm
    _ ≤ S ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hdm : (d * m0) ^ a ≤ S ^ 2 := by
    calc (d * m0) ^ a ≤ (d * m0) ^ 1 := Nat.pow_le_pow_right (Nat.mul_pos hd (mC_pos hd)) ha
      _ = d * m0 := pow_one _
      _ ≤ S * S := Nat.mul_le_mul hSd hSm
      _ = S ^ 2 := by ring
  have hdm1 : 1 ≤ (d * m0) ^ a := Nat.one_le_pow _ _ (Nat.mul_pos hd (mC_pos hd))
  have hvb := bb_vbar (d := d) hV a
  have hw : ∀ o r, |wt d W o r| ≤ L0 d := bb_wt hd hW
  have hsw : ∀ k < K, ∀ r, |(τ k).2.2.2 * wt d W (τ k).2.2.1 r| ≤ ((1 * L0 d : ℕ) : ℤ) :=
    fun k hk r => bb_abs_mul (by exact_mod_cast (hτ k hk).2.2) (hw _ r)
  intro m
  induction m with
  | zero =>
    intro x hx
    have hz := bb_zop hd hW hV a ha x (by simpa using hx)
    have hxi : ∀ k < K, |x (τ k).1| ≤ ((1 : ℕ) : ℤ) := fun k hk => by
      simpa using hx _ (by simpa using (hτ k hk).1)
    have hswx : ∀ k < K, ∀ r, |(τ k).2.2.2 * wt d W (τ k).2.2.1 r * x (τ k).1| ≤ ((1 * L0 d * 1 : ℕ) : ℤ) :=
      fun k hk r => bb_abs_mul (hsw k hk r) (hxi k hk)
    simp only [hP, add_zero]
    refine ⟨fun r μ ν => ?_, fun r => ?_, fun r μ ν => ?_, fun r => ?_⟩
    · have := bb_sum (range K) _ (fun k hk => bb_sm (hsw k (mem_range.1 hk) r)
        (bb_mm (bb_mm (bb_cb hvb _ (hτ k (mem_range.1 hk)).1) (bb_E (r := d) (c := d) μ ν)) (bb_cb hvb _ (hτ k (mem_range.1 hk)).2.1)))
      refine bb_mono ?_ this
      rw [card_range, zero_add, pow_one]
      calc K * (1 * L0 d * (d * (d * (d * m0) ^ a * 1) * (d * m0) ^ a)) ≤ S * (1 * S * (S * (S * S ^ 2 * 1) * S ^ 2)) := by
            gcongr
        _ = S ^ 8 := by ring
        _ ≤ S ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
    · have := bb_sum (range K) _ (fun k hk => bb_sm (hswx k (mem_range.1 hk) r) (bb_cb hvb _ (hτ k (mem_range.1 hk)).2.1))
      refine bb_mono ?_ this
      rw [card_range, zero_add, pow_one]
      calc K * (1 * L0 d * 1 * (d * m0) ^ a) ≤ S * (1 * S * 1 * S ^ 2) := by gcongr
        _ = S ^ 4 := by ring
        _ ≤ S ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
    · have := bb_sum (range K) _ (fun k hk => bb_sm (hsw k (mem_range.1 hk) r)
        (bb_mm (bb_mm (bb_cb hz _ (hτ k (mem_range.1 hk)).1) (bb_E (r := d) (c := d) μ ν))
          (bb_cb hvb _ (hτ k (mem_range.1 hk)).2.1)))
      refine bb_mono ?_ this
      rw [card_range]
      calc K * (1 * L0 d * (d * (d * (d * (m0 * L0 d)) * 1) * (d * m0) ^ a)) ≤ S * (1 * S * (S * (S * (S * (S * S)) * 1) * S ^ 2)) := by
            gcongr
        _ = S ^ 9 := by ring
        _ = (S ^ 9) ^ 1 := (pow_one _).symm
        _ ≤ (S ^ 9) ^ (2 * a + 0 + 1) := Nat.pow_le_pow_right hP1 (by omega)
    · have := bb_sum (range K) _ (fun k hk => bb_sm (hswx k (mem_range.1 hk) r) (bb_cb hz _ (hτ k (mem_range.1 hk)).2.1))
      refine bb_mono ?_ this
      rw [card_range]
      calc K * (1 * L0 d * 1 * (d * (m0 * L0 d))) ≤ S * (1 * S * 1 * (S * (S * S))) := by gcongr
        _ = S ^ 5 := by ring
        _ ≤ S ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ = (S ^ 9) ^ 1 := (pow_one _).symm
        _ ≤ (S ^ 9) ^ (2 * a + 0 + 1) := Nat.pow_le_pow_right hP1 (by omega)
  | succ m ih =>
    intro x hx
    set P := S ^ 9 with hPdef
    set g := a + m with hg
    have hx0 : ∀ l < len d (a + m), |x l| ≤ 1 := fun l hl => hx l (by rw [← add_assoc, len_succ]; omega)
    have hx1 : ∀ l < len d (a + m), |vsh (len d (a + m)) x l| ≤ 1 :=
      fun l hl => hx _ (by rw [← add_assoc, len_succ]; omega)
    obtain ⟨q0, r0, t0, l0⟩ := ih x hx0
    obtain ⟨q1, r1, t1, l1⟩ := ih _ hx1
    have hc0 := bb_com hd hW (a + m) x hx0
    have hc1 := bb_com hd hW (a + m) _ hx1
    have hu := bb_zb hd (vecM_hst_abs _ _ _ hc0 hc1 hd)
    have hM : ∀ μ ν b, ∀ μ' < d, ∀ ν' < d, |mm d (E μ ν) (Hb d V b) μ' ν'| ≤ ((d * 1 * m0 : ℕ) : ℤ) :=
      fun μ ν b μ' hμ' ν' hν' => bb_mm (bb_E (r := d) (c := d) μ ν) (bb_Hb (d := d) hV b) μ' hμ' ν' hν'
    have hLP : L0 d ^ (g + 1) ≤ P ^ (g + 1) := Nat.pow_le_pow_left (hSL.trans hSP) _
    have pw : ∀ e f, e ≤ f → P ^ e ≤ P ^ f := fun e f h => Nat.pow_le_pow_right hP1 h
    have hZ : ∀ X : ℕ, X ≤ S ^ 6 * P ^ (2 * g + m + 3) → 2 * (d * d * (1 * X)) ≤ P ^ (2 * (a + (m + 1)) + (m + 1) + 1) := by
      intro X hX
      calc 2 * (d * d * (1 * X)) ≤ 2 * (d * d * (1 * (S ^ 6 * P ^ (2 * g + m + 3)))) := by gcongr
        _ ≤ S * (S * S * (1 * (S ^ 6 * P ^ (2 * g + m + 3)))) := by gcongr
        _ = P * P ^ (2 * g + m + 3) := by rw [hPdef]; ring
        _ = P ^ (2 * (a + (m + 1)) + (m + 1) + 1) := by rw [← pow_succ']; congr 1; omega
    have hrows : (a + (m + 1) + 1) * lB d = lB d + (a + m + 1) * lB d := by ring
    simp only [hP]
    refine ⟨fun r μ ν => ?_, fun r => ?_, fun r μ ν => ?_, fun r => ?_⟩
    · have := bb_sum (range 2) _ (fun b _ => bb_sum (range (d * d)) _ (fun r' _ => bb_sm (Nc_abs (d := d) hW b r r')
        (bb_mm (bb_Hb (d := d) hV b) (bb_ev _ _ (fun μ' _ ν' _ => q0 r' μ' ν') (hM μ ν b)))))
      refine bb_mono ?_ this
      simp only [card_range]
      calc 2 * (d * d * (1 * (d * m0 * (d * (d * (d * 1 * m0 * P ^ (m + 1)))))))
          ≤ S * (S * S * (1 * (S * S * (S * (S * (S * 1 * S * P ^ (m + 1))))))) := by gcongr
        _ = P * P ^ (m + 1) := by rw [hPdef]; ring
        _ = P ^ (m + 1 + 1) := by rw [← pow_succ']
    · have := bb_sum (range 2) (fun b => ∑ r' ∈ range (d * d), sm (Nc d W b r r')
          (mm d (Hb d V b) ((if b = 0 then (hP d W V a τ K m x).R else (hP d W V a τ K m (vsh (len d (a + m)) x)).R) r')))
        (fun b _ => bb_sum (range (d * d)) _ (fun r' _ => bb_sm (Nc_abs (d := d) hW b r r')
          (bb_mm (bb_Hb (d := d) hV b) (by split_ifs; exacts [r0 r', r1 r']))))
      refine bb_mono ?_ this
      simp only [card_range]
      calc 2 * (d * d * (1 * (d * m0 * P ^ (m + 1)))) ≤ S * (S * S * (1 * (S * S * P ^ (m + 1)))) := by gcongr
        _ ≤ P * P ^ (m + 1) := by
          rw [hPdef]; have : S * (S * S * (1 * (S * S * (S ^ 9) ^ (m + 1)))) = S ^ 5 * (S ^ 9) ^ (m + 1) := by ring
          rw [this]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
        _ = P ^ (m + 1 + 1) := by rw [← pow_succ']
    · rw [hrows]
      have hT : ∀ b ∈ range 2, ∀ r' ∈ range (d * d), BB (lB d + (a + m + 1) * lB d) d
          (sm (Nc d W b r r') (vst (lB d)
            (mm d (mm (mC d) (zb d (vecM d (hst d (com d W (a + m) x) (com d W (a + m) (vsh (len d (a + m)) x)))))
              (Jb d b)) (ev d ((hP d W V a τ K m x).Q r') (mm d (E μ ν) (Hb d V b))))
            (ev d ((if b = 0 then (hP d W V a τ K m x).T else (hP d W V a τ K m (vsh (len d (a + m)) x)).T) r')
              (mm d (E μ ν) (Hb d V b))))) (1 * (S ^ 6 * P ^ (2 * g + m + 3))) := by
        intro b _ r' _
        refine bb_sm (Nc_abs (d := d) hW b r r') (bb_vst (bb_mono ?_ (bb_mm (bb_mm hu (bb_Jb (d := d) (r := mC d) (c := d) b))
          (bb_ev _ _ (fun μ' _ ν' _ => q0 r' μ' ν') (hM μ ν b)))) (bb_mono ?_ (bb_ev _ _
            (fun μ' _ ν' _ => by split_ifs; exacts [t0 r' μ' ν', t1 r' μ' ν']) (hM μ ν b))))
        · calc d * (m0 * L0 d ^ (a + m + 1) * 1) * (d * (d * (d * 1 * m0 * P ^ (m + 1))))
              = (d * m0 * d * d * d * m0) * (L0 d ^ (g + 1) * P ^ (m + 1)) := by rw [hg]; ring
            _ ≤ (S * S * S * S * S * S) * (P ^ (g + 1) * P ^ (m + 1)) := by gcongr
            _ = S ^ 6 * P ^ (g + m + 2) := by rw [← pow_add]; ring_nf
            _ ≤ S ^ 6 * P ^ (2 * g + m + 3) := Nat.mul_le_mul_left _ (pw _ _ (by omega))
        · calc d * (d * (d * 1 * m0 * P ^ (2 * (a + m) + m + 1))) = (d * d * d * m0) * P ^ (2 * g + m + 1) := by
                rw [hg]; ring
            _ ≤ (S * S * S * S * S * S) * P ^ (2 * g + m + 3) := by
                refine Nat.mul_le_mul ?_ (pw _ _ (by omega))
                calc d * d * d * m0 ≤ S * S * S * S := by gcongr
                  _ ≤ S * S * S * S * S := Nat.le_mul_of_pos_right _ (by omega)
                  _ ≤ S * S * S * S * S * S := Nat.le_mul_of_pos_right _ (by omega)
            _ = S ^ 6 * P ^ (2 * g + m + 3) := by ring
      have := bb_sum (range 2) _ (fun b hb => bb_sum (range (d * d)) _ (hT b hb))
      refine bb_mono ?_ this
      simp only [card_range]
      exact hZ _ le_rfl |>.trans' (by ring_nf; rfl)
    · rw [hrows]
      have hL : ∀ b ∈ range 2, ∀ r' ∈ range (d * d), BB (lB d + (a + m + 1) * lB d) d
          (sm (Nc d W b r r') (vst (lB d)
            (mm d (mm (mC d) (zb d (vecM d (hst d (com d W (a + m) x) (com d W (a + m) (vsh (len d (a + m)) x)))))
              (Jb d b)) ((if b = 0 then (hP d W V a τ K m x).R else (hP d W V a τ K m (vsh (len d (a + m)) x)).R) r'))
            ((if b = 0 then (hP d W V a τ K m x).L else (hP d W V a τ K m (vsh (len d (a + m)) x)).L) r')))
          (1 * (S ^ 6 * P ^ (2 * g + m + 3))) := by
        intro b _ r' _
        refine bb_sm (Nc_abs (d := d) hW b r r') (bb_vst (bb_mono ?_ (bb_mm (bb_mm hu (bb_Jb (d := d) (r := mC d) (c := d) b))
          (by split_ifs; exacts [r0 r', r1 r']))) (bb_mono ?_ (by split_ifs; exacts [l0 r', l1 r'])))
        · calc d * (m0 * L0 d ^ (a + m + 1) * 1) * P ^ (m + 1) = (d * m0) * (L0 d ^ (g + 1) * P ^ (m + 1)) := by
                rw [hg]; ring
            _ ≤ (S * S * S * S * S * S) * (P ^ (g + 1) * P ^ (m + 1)) := by
                refine Nat.mul_le_mul ?_ (Nat.mul_le_mul hLP le_rfl)
                calc d * m0 ≤ S * S := by gcongr
                  _ ≤ S * S * S := Nat.le_mul_of_pos_right _ (by omega)
                  _ ≤ S * S * S * S := Nat.le_mul_of_pos_right _ (by omega)
                  _ ≤ S * S * S * S * S := Nat.le_mul_of_pos_right _ (by omega)
                  _ ≤ S * S * S * S * S * S := Nat.le_mul_of_pos_right _ (by omega)
            _ = S ^ 6 * P ^ (g + m + 2) := by rw [← pow_add]; ring_nf
            _ ≤ S ^ 6 * P ^ (2 * g + m + 3) := Nat.mul_le_mul_left _ (pw _ _ (by omega))
        · calc P ^ (2 * (a + m) + m + 1) = 1 * P ^ (2 * g + m + 1) := by rw [hg]; ring
            _ ≤ S ^ 6 * P ^ (2 * g + m + 3) := Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega)) (pw _ _ (by omega))
      have := bb_sum (range 2) _ (fun b hb => bb_sum (range (d * d)) _ (hL b hb))
      refine bb_mono ?_ this
      simp only [card_range]
      exact hZ _ le_rfl |>.trans' (by ring_nf; rfl)

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_honest -/
section

/-! # Corollary 6.16, part 14: completeness of node proofs with an explicit validity bound -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile

section
variable {d : ℕ}

theorem coef_circ (D : Circuit) : ∀ l ∈ circLayers D, ∀ t ∈ l, |t.2.2.2| ≤ 1 := by
  intro l hl t ht
  simp only [circLayers, List.mem_append, List.mem_singleton] at hl
  rcases hl with hl | rfl
  · simp only [gateLayers, List.mem_mapIdx] at hl
    obtain ⟨k, hk, rfl⟩ := hl
    simp only [gateLayer, List.mem_append, copyTerms, List.mem_map, List.mem_range] at ht
    rcases ht with ⟨c, _, rfl⟩ | ht
    · simp
    · generalize D.gates[k] = g at ht
      cases g with
      | const b => cases b <;> simp [gateTerms] at ht; subst ht; simp
      | not i => simp [gateTerms] at ht; rcases ht with rfl | rfl <;> simp
      | and i j => simp [gateTerms] at ht; subst ht; simp
      | or i j => simp [gateTerms] at ht; rcases ht with rfl | rfl | rfl <;> simp
  · simp only [outLayer, List.mem_cons, List.mem_map, List.mem_range] at ht
    rcases ht with rfl | ⟨u, _, rfl⟩ <;> simp

theorem len_circ (D : Circuit) (hD : D.WF) : ∀ l ∈ circLayers D, l.length ≤ D.nIn + D.gates.length + 4 := by
  intro l hl
  simp only [circLayers, List.mem_append, List.mem_singleton] at hl
  rcases hl with hl | rfl
  · simp only [gateLayers, List.mem_mapIdx] at hl
    obtain ⟨k, hk, rfl⟩ := hl
    simp only [gateLayer, List.length_append, copyTerms, List.length_map, List.length_range]
    have : (gateTerms (D.nIn + k + 1) D.gates[k]).length ≤ 3 := by
      generalize D.gates[k] = g
      cases g with
      | const b => cases b <;> simp [gateTerms]
      | not i => simp [gateTerms]
      | and i j => simp [gateTerms]
      | or i j => simp [gateTerms]
    omega
  · have := outs_len_le D hD; simp [outLayer]; omega

theorem coef_first (L v : ℕ) : ∀ t ∈ firstLayer L v, |t.2.2.2| ≤ 1 := by
  intro t ht
  simp only [firstLayer, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at ht
  rcases ht with rfl | ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩ <;> simp

theorem Sz_mono (K K' : ℕ) (h : K ≤ K') : Sz d K ≤ Sz d K' := by
  unfold Sz; gcongr

/-- The steps of the node chain. -/
theorem mem_levsM (C : RTC) (h : ℕ) (s : Step) (m : ℕ) (hs : (s, m) ∈ levsM d C h) :
    ∃ k ≤ h, m = h - k ∧ s ∈ lev d C k := by
  simp only [levsM, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at hs
  obtain ⟨k, hk, s', hs', rfl, rfl⟩ := hs
  exact ⟨k, by omega, rfl, hs'⟩

/-- **Completeness of node proofs** with the validity bound `B ≥ Φ^{3h+1}`. -/
theorem node_complete' (hd : 0 < d) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V)
    (hW : Bin W) (hV : Bin V) (B : ℕ) (C : RTC) (h K : ℕ) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (hh : h ≤ C.p)
    (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * h + 1) ≤ B) :
    nver d W V B C h K (C.nodeVal h (bitsBE (C.p - h) K)) (hprfs d W V (levsM d C h) (inp d C.p K h)) := by
  refine node_complete hd W V hWs hVs B C h K ?_ hC hL hh
  intro s m hsm X hX
  obtain ⟨k, hk, rfl, hs⟩ := mem_levsM C h s _ hsm
  -- the shape of the step
  have hshape : s.1 ≤ 1 ∧ s.1 + (h - k) ≤ h ∧ (∀ t ∈ s.2, |t.2.2.2| ≤ 1) ∧ s.2.length ≤ L0 d + 4 ∧ StepOK d s := by
    simp only [lev] at hs
    split_ifs at hs with hk0
    · simp only [List.mem_map] at hs
      obtain ⟨l, hl, rfl⟩ := hs
      have hleaf : C.leaf.nIn + C.leaf.gates.length + 2 ≤ L0 d := by
        have : C.leaf.size ≤ C.size := by simp [RTC.size]
        simp only [Circuit.size] at this; omega
      exact ⟨by simp, by simp, coef_circ _ l hl, by have := len_circ _ hC.2.1 l hl; simp; omega,
        circLayers_ok _ hC.2.1 hleaf l hl⟩
    · have hcs := combAt_size C hC k (by omega) (by omega)
      have hwf := hC.2.2.2 k (by omega) (by omega)
      simp only [List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨l, hl, rfl⟩
      · have hv : 2 * C.width (k - 1) + 2 ≤ L0 d := by
          have := hwf.2; simp only [Circuit.size] at hcs; omega
        refine ⟨le_rfl, by omega, coef_first _ _, ?_, firstLayer_ok _ hv⟩
        simp [firstLayer]; omega
      · exact ⟨by simp, by simp, coef_circ _ l hl, by have := len_circ _ hwf.1 l hl; simp only [Circuit.size] at hcs; simp; omega,
          circLayers_ok _ hwf.1 (by simp only [Circuit.size] at hcs; omega) l hl⟩
  obtain ⟨ha, hag, hcoef, hlen, hok⟩ := hshape
  have hτ : ∀ k' < s.2.length, (tauOf s.2 k').1 < len d s.1 ∧ (tauOf s.2 k').2.1 < len d s.1 ∧ |(tauOf s.2 k').2.2.2| ≤ 1 :=
    fun k' hk' => ⟨(hok _ (mem_tauOf _ k' hk')).1, (hok _ (mem_tauOf _ k' hk')).2.1, hcoef _ (mem_tauOf _ k' hk')⟩
  obtain ⟨-, -, hT, hLb⟩ := hP_bound hd W V hW hV s.1 ha (tauOf s.2) s.2.length hτ (h - k) X hX
  have hS1 : 1 ≤ Sz d s.2.length := (Sz_facts hd _).2.2.2.2.2
  have hmono : (Sz d s.2.length ^ 9) ^ (2 * (s.1 + (h - k)) + (h - k) + 1) ≤ B := by
    refine le_trans ?_ hB
    calc (Sz d s.2.length ^ 9) ^ (2 * (s.1 + (h - k)) + (h - k) + 1) ≤ (Sz d (L0 d + 4) ^ 9) ^ (2 * (s.1 + (h - k)) + (h - k) + 1) := by
          gcongr; exact Sz_mono _ _ hlen
      _ ≤ (Sz d (L0 d + 4) ^ 9) ^ (3 * h + 1) := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by
          have := (Sz_facts hd (L0 d + 4)).2.2.2.2.2; omega)) (by omega)
  exact ⟨fun r μ ν i hi j hj => (hT r μ ν i hi j hj).trans (by exact_mod_cast hmono),
    fun r i hi j hj => (hLb r i hi j hj).trans (by exact_mod_cast hmono)⟩

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_nm -/
section

/-! # Corollary 6.16, part 15: honest parents are merges of honest children -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS

section
variable (d : ℕ)

/-- `XP` is the concatenation of `X0` and `X1` (each of height `G`), where it is read. -/
def HalfRel (G : ℕ) (XP X0 X1 : Vec) : Prop :=
  (∀ l < len d G, XP l = X0 l) ∧ (∀ l < len d G, XP (len d G + l) = X1 l)

/-- Two layer proofs agree where they are read (`T`, `L` on the box of input height `g`). -/
def TEq (g : ℕ) (P P' : LP) : Prop :=
  P.Q = P'.Q ∧ P.R = P'.R ∧ P.y = P'.y ∧
  (∀ r < d * d, ∀ μ < d, ∀ ν < d, ∀ i < (g + 1) * lB d, ∀ j < d, P.T r μ ν i j = P'.T r μ ν i j) ∧
  (∀ r < d * d, ∀ i < (g + 1) * lB d, ∀ j < d, P.L r i j = P'.L r i j)

end

section
variable {d : ℕ}

theorem vsh_vsh (a b : ℕ) (x : Vec) : vsh a (vsh b x) = vsh (b + a) x := by
  funext i; simp [vsh, add_assoc]

/-- A step preserves the half structure. -/
theorem bwS_half (hd : 0 < d) (s : Step) (hs : StepOK d s) (m : ℕ) (XP X0 X1 : Vec)
    (h : HalfRel d (s.1 + m) XP X0 X1) : HalfRel d m (bwS d s XP) (bwS d s X0) (bwS d s X1) := by
  have hτ : ∀ t ∈ s.2, t.1 < len d s.1 ∧ t.2.1 < len d s.1 := fun t ht => ⟨(hs t ht).1, (hs t ht).2.1⟩
  constructor
  · intro l hl
    have hj := div_lt_pow hd m l hl
    simp only [bwS, bw, show tauOf s.2 = fun k => s.2.getD k (0, 0, 0, 0) from rfl, ← ltl_eq_lout]
    refine congrFun (ltl_congr s.2 _ hτ _ _ (fun i hi => ?_)) _
    simp only [vsh]
    refine h.1 _ ?_
    calc l / L0 d * len d s.1 + i < l / L0 d * len d s.1 + len d s.1 := by omega
      _ = (l / L0 d + 1) * len d s.1 := by ring
      _ ≤ 2 ^ m * len d s.1 := Nat.mul_le_mul_right _ hj
      _ = len d (s.1 + m) := by simp [len, pow_add]; ring
  · intro l hl
    have hj := div_lt_pow hd m l hl
    simp only [bwS, bw, show tauOf s.2 = fun k => s.2.getD k (0, 0, 0, 0) from rfl, ← ltl_eq_lout,
      vsh_mod hd, vsh_div hd]
    refine congrFun (ltl_congr s.2 _ hτ _ _ (fun i hi => ?_)) _
    simp only [vsh]
    rw [show (2 ^ m + l / L0 d) * len d s.1 + i = len d (s.1 + m) + (l / L0 d * len d s.1 + i) by
      simp [len, pow_add]; ring]
    refine h.2 _ ?_
    calc l / L0 d * len d s.1 + i < l / L0 d * len d s.1 + len d s.1 := by omega
      _ = (l / L0 d + 1) * len d s.1 := by ring
      _ ≤ 2 ^ m * len d s.1 := Nat.mul_le_mul_right _ hj
      _ = len d (s.1 + m) := by simp [len, pow_add]; ring

/-- The leaf inputs of a node split into those of its children. -/
theorem inp_half (hd : 0 < d) (p K h : ℕ) :
    HalfRel d h (inp d p K (h + 1)) (inp d p (2 * K) h) (inp d p (2 * K + 1) h) := by
  constructor
  · intro l hl
    simp only [inp, hl, if_true, show l < len d (h + 1) by rw [len_succ]; omega]
    congr 3; ring
  · intro l hl
    simp only [inp, hl, if_true, show len d h + l < len d (h + 1) by rw [len_succ]; omega, vsh_mod hd, vsh_div hd]
    rw [show K * 2 ^ (h + 1) + (2 ^ h + l / L0 d) = (2 * K + 1) * 2 ^ h + l / L0 d by ring]

/-- Agreement of tables on the box of input height `g`. -/
def BoxEqT (g : ℕ) (T T' : ℕ → ℕ → ℕ → Mat) : Prop :=
  ∀ r < d * d, ∀ μ < d, ∀ ν < d, ∀ i < (g + 1) * lB d, ∀ j < d, T r μ ν i j = T' r μ ν i j

def BoxEqL (g : ℕ) (L L' : ℕ → Mat) : Prop :=
  ∀ r < d * d, ∀ i < (g + 1) * lB d, ∀ j < d, L r i j = L' r i j

theorem ev_box (F F' : ℕ → ℕ → Mat) (M : Mat) (i j : ℕ)
    (h : ∀ μ < d, ∀ ν < d, F μ ν i j = F' μ ν i j) : ev d F M i j = ev d F' M i j := by
  simp only [ev, Finset.sum_apply, sm]
  exact sum_congr rfl (fun μ hμ => sum_congr rfl (fun ν hν => by rw [h μ (mem_range.1 hμ) ν (mem_range.1 hν)]))

theorem mergeT_congr (W V C0 C1 : Mat) (Q : ℕ → ℕ → ℕ → Mat) (g : ℕ) (T0 T0' T1 T1' : ℕ → ℕ → ℕ → Mat)
    (h0 : BoxEqT (d := d) g T0 T0') (h1 : BoxEqT (d := d) g T1 T1') :
    BoxEqT (d := d) (g + 1) (mergeT d W V C0 C1 Q T0 T1) (mergeT d W V C0 C1 Q T0' T1') := by
  intro r _ μ _ ν _ i hi j hj
  simp only [mergeT, Finset.sum_apply, sm]
  refine sum_congr rfl (fun b hb => sum_congr rfl (fun r' hr' => ?_))
  congr 1
  simp only [vst]
  have hi' : ¬ i < lB d → i - lB d < (g + 1) * lB d := fun _ => by
    rw [show (g + 1 + 1) * lB d = lB d + (g + 1) * lB d by ring] at hi; omega
  split_ifs with hil hb0
  · rfl
  · exact ev_box _ _ _ _ _ (fun μ' hμ' ν' hν' => h0 r' (mem_range.1 hr') μ' hμ' ν' hν' _ (hi' hil) j hj)
  · exact ev_box _ _ _ _ _ (fun μ' hμ' ν' hν' => h1 r' (mem_range.1 hr') μ' hμ' ν' hν' _ (hi' hil) j hj)

theorem mergeL_congr (W V C0 C1 : Mat) (R0 R1 R0' R1' : ℕ → Mat) (g : ℕ) (L0' L0'' L1' L1'' : ℕ → Mat)
    (hr0 : ∀ r < d * d, R0 r = R0' r) (hr1 : ∀ r < d * d, R1 r = R1' r)
    (h0 : BoxEqL (d := d) g L0' L0'') (h1 : BoxEqL (d := d) g L1' L1'') :
    BoxEqL (d := d) (g + 1) (mergeL d W V C0 C1 R0 R1 L0' L1') (mergeL d W V C0 C1 R0' R1' L0'' L1'') := by
  intro r _ i hi j hj
  simp only [mergeL, Finset.sum_apply, sm]
  refine sum_congr rfl (fun b hb => sum_congr rfl (fun r' hr' => ?_))
  have hr'' := mem_range.1 hr'
  have hi' : ¬ i < lB d → i - lB d < (g + 1) * lB d := fun _ => by
    rw [show (g + 1 + 1) * lB d = lB d + (g + 1) * lB d by ring] at hi; omega
  congr 1
  by_cases hb0 : b = 0
  · simp only [hb0, if_true, vst, hr0 r' hr'']
    split_ifs with hil
    · rfl
    · exact h0 r' hr'' _ (hi' hil) j hj
  · simp only [hb0, if_false, vst, hr1 r' hr'']
    split_ifs with hil
    · rfl
    · exact h1 r' hr'' _ (hi' hil) j hj

theorem zop_congr (hd : 0 < d) (W V : Mat) : ∀ g (x x' : Vec), (∀ l < len d g, x l = x' l) →
    ∀ i < (g + 1) * lB d, ∀ c, zop d W V g x i c = zop d W V g x' i c
  | 0, x, x', h, i, hi, c => by
    simp only [zop, zb]; split_ifs
    · exact h _ (by simp only [len, pow_zero, mul_one]; exact Nat.div_lt_of_lt_mul (by rw [lB_eq] at hi; simpa [mul_comm] using hi))
    · rfl
  | g + 1, x, x', h, i, hi, c => by
    have hc0 : com d W g x = com d W g x' := com_congr hd W g _ _ (fun l hl => h l (by rw [len_succ]; omega))
    have hc1 : com d W g (vsh (len d g) x) = com d W g (vsh (len d g) x') :=
      com_congr hd W g _ _ (fun l hl => h _ (by rw [len_succ]; omega))
    simp only [zop, hc0, hc1, vst]
    split_ifs with hil
    · rfl
    · have hi' : i - lB d < (g + 1) * lB d := by
        rw [show (g + 1 + 1) * lB d = lB d + (g + 1) * lB d by ring] at hi; omega
      simp only [hst]; split_ifs
      · exact zop_congr hd W V g x x' (fun l hl => h l (by rw [len_succ]; omega)) _ hi' _
      · exact zop_congr hd W V g _ _ (fun l hl => h _ (by rw [len_succ]; omega)) _ hi' _

/-- **Box-congruence of honest proofs**: they depend only on the input below its length. -/
theorem hP_congr (hd : 0 < d) (W V : Mat) (a : ℕ) (τ : ℕ → Term) (K : ℕ)
    (hτ : ∀ k < K, (τ k).1 < len d a ∧ (τ k).2.1 < len d a) :
    ∀ m (x x' : Vec), (∀ l < len d (a + m), x l = x' l) → TEq d (a + m) (hP d W V a τ K m x) (hP d W V a τ K m x')
  | 0, x, x', h => by
    have hx : ∀ k < K, x (τ k).1 = x' (τ k).1 ∧ x (τ k).2.1 = x' (τ k).2.1 :=
      fun k hk => ⟨h _ (by simpa using (hτ k hk).1), h _ (by simpa using (hτ k hk).2)⟩
    simp only [hP, add_zero] at h ⊢
    refine ⟨rfl, ?_, ?_, fun r _ μ _ ν _ i hi j hj => ?_, fun r _ i hi j hj => ?_⟩
    · funext r; simp only [baseR]; exact sum_congr rfl (fun k hk => by rw [(hx k (mem_range.1 hk)).1])
    · funext r; simp only [baseY]
      exact sum_congr rfl (fun k hk => by rw [(hx k (mem_range.1 hk)).1, (hx k (mem_range.1 hk)).2])
    · simp only [baseT, Finset.sum_apply, sm, mm, cb]
      refine sum_congr rfl (fun k _ => ?_); congr 1
      refine sum_congr rfl (fun l _ => ?_); congr 1
      refine sum_congr rfl (fun l' hl' => ?_); congr 1
      rw [if_pos (mem_range.1 hl'), if_pos (mem_range.1 hl'), zop_congr hd W V a x x' h i hi]
    · simp only [baseL, Finset.sum_apply, sm, cb, hj, if_true]
      refine sum_congr rfl (fun k hk => ?_)
      rw [(hx k (mem_range.1 hk)).1, zop_congr hd W V a x x' h i hi]
  | m + 1, x, x', h => by
    have h0 : ∀ l < len d (a + m), x l = x' l := fun l hl => h l (by rw [← add_assoc, len_succ]; omega)
    have h1 : ∀ l < len d (a + m), vsh (len d (a + m)) x l = vsh (len d (a + m)) x' l :=
      fun l hl => h _ (by rw [← add_assoc, len_succ]; omega)
    obtain ⟨q0, r0, y0, t0, l0⟩ := hP_congr hd W V a τ K hτ m x x' h0
    obtain ⟨q1, r1, y1, t1, l1⟩ := hP_congr hd W V a τ K hτ m _ _ h1
    have hc0 := com_congr hd W (a + m) x x' h0
    have hc1 := com_congr hd W (a + m) _ _ h1
    simp only [hP]
    rw [← add_assoc]
    refine ⟨by rw [q0], by rw [r0, r1], by rw [y0, y1], ?_, ?_⟩
    · rw [hc0, hc1, q0]; exact mergeT_congr W V _ _ _ _ _ _ _ _ t0 t1
    · rw [hc0, hc1, r0, r1]; exact mergeL_congr W V _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) l0 l1

/-- The canonical (stored) form of a layer proof at input height `g`: zero off the index box. -/
def canonP (d' g : ℕ) (π : LPf) : LPf :=
  ⟨fun r μ ν i j => if r < d' * d' ∧ μ < d' ∧ ν < d' ∧ i < (g + 1) * lB d' ∧ j < d' then π.T r μ ν i j else 0,
   fun r i j => if r < d' * d' ∧ i < (g + 1) * lB d' ∧ j < d' then π.L r i j else 0⟩

def toLPf (P : LP) : LPf := ⟨P.T, P.L⟩

/-- **`Merge` on stored layer proofs**, with the digest `Q` and the children's input commitments. -/
def nmergeStep (d' : ℕ) (W V : Mat) (g : ℕ) (Q : ℕ → ℕ → ℕ → Mat) (C0 C1 : Mat) (π0 π1 : LPf) : LPf :=
  canonP d' (g + 1) ⟨mergeT d' W V C0 C1 Q π0.T π1.T,
    mergeL d' W V C0 C1 (derR d' W V g π0.T) (derR d' W V g π1.T) π0.L π1.L⟩

theorem canonP_ext (g : ℕ) (π π' : LPf) (hT : BoxEqT (d := d) g π.T π'.T) (hL : BoxEqL (d := d) g π.L π'.L) :
    canonP d g π = canonP d g π' := by
  simp only [canonP, LPf.mk.injEq]
  constructor
  · funext r μ ν i j; split_ifs with h
    · exact hT r h.1 μ h.2.1 ν h.2.2.1 i h.2.2.2.1 j h.2.2.2.2
    · rfl
  · funext r i j; split_ifs with h
    · exact hL r h.1 i h.2.1 j h.2.2
    · rfl

theorem canon_boxT (g : ℕ) (π : LPf) : BoxEqT (d := d) g (canonP d g π).T π.T := by
  intro r hr μ hμ ν hν i hi j hj; simp [canonP, hr, hμ, hν, hi, hj]

theorem canon_boxL (g : ℕ) (π : LPf) : BoxEqL (d := d) g (canonP d g π).L π.L := by
  intro r hr i hi j hj; simp [canonP, hr, hi, hj]

theorem derR_box (W V : Mat) (g : ℕ) (T T' : ℕ → ℕ → ℕ → Mat) (h : BoxEqT (d := d) g T T') :
    ∀ r < d * d, derR d W V g T r = derR d W V g T' r := by
  intro r hr; funext i j; simp only [derR]; split_ifs with hij
  · congr 1; simp only [mm, Finset.sum_apply]
    refine sum_congr rfl (fun l hl => ?_); congr 1
    exact sum_congr rfl (fun μ hμ => h r hr μ (mem_range.1 hμ) μ (mem_range.1 hμ) l (mem_range.1 hl) j hij.2)
  · rfl

theorem boxT_trans {g : ℕ} {A B C : ℕ → ℕ → ℕ → Mat} (h1 : BoxEqT (d := d) g A B) (h2 : BoxEqT (d := d) g B C) :
    BoxEqT (d := d) g A C := fun r hr μ hμ ν hν i hi j hj => (h1 r hr μ hμ ν hν i hi j hj).trans (h2 r hr μ hμ ν hν i hi j hj)

theorem boxL_trans {g : ℕ} {A B C : ℕ → Mat} (h1 : BoxEqL (d := d) g A B) (h2 : BoxEqL (d := d) g B C) :
    BoxEqL (d := d) g A C := fun r hr i hi j hj => (h1 r hr i hi j hj).trans (h2 r hr i hi j hj)

/-- **Merging honest stored proofs gives the honest parent proof** (per step). -/
theorem merge_step_honest (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (hV : Sup d (mC d) V)
    (s : Step) (hs : StepOK d s) (m : ℕ) (XP X0 X1 : Vec) (hh : HalfRel d (s.1 + m) XP X0 X1) :
    nmergeStep d W V (s.1 + m) (hQ d W V s.1 (tauOf s.2) s.2.length m) (com d W (s.1 + m) X0) (com d W (s.1 + m) X1)
      (canonP d (s.1 + m) (toLPf (hP d W V s.1 (tauOf s.2) s.2.length m X0)))
      (canonP d (s.1 + m) (toLPf (hP d W V s.1 (tauOf s.2) s.2.length m X1))) =
    canonP d (s.1 + m + 1) (toLPf (hP d W V s.1 (tauOf s.2) s.2.length (m + 1) XP)) := by
  have hτ : ∀ k < s.2.length, (tauOf s.2 k).1 < len d s.1 ∧ (tauOf s.2 k).2.1 < len d s.1 :=
    fun k hk => ⟨(hs _ (mem_tauOf _ k hk)).1, (hs _ (mem_tauOf _ k hk)).2.1⟩
  set τ := tauOf s.2
  set K := s.2.length
  obtain ⟨q0, r0, -, t0, l0⟩ := hP_congr hd W V s.1 τ K hτ m X0 XP (fun l hl => (hh.1 l hl).symm)
  obtain ⟨q1, r1, -, t1, l1⟩ := hP_congr hd W V s.1 τ K hτ m X1 (vsh (len d (s.1 + m)) XP)
    (fun l hl => (hh.2 l hl).symm)
  have hc0 : com d W (s.1 + m) X0 = com d W (s.1 + m) XP := com_congr hd W _ _ _ (fun l hl => (hh.1 l hl).symm)
  have hc1 : com d W (s.1 + m) X1 = com d W (s.1 + m) (vsh (len d (s.1 + m)) XP) :=
    com_congr hd W _ _ _ (fun l hl => (hh.2 l hl).symm)
  have hR : ∀ (X : Vec), ∀ r < d * d, derR d W V (s.1 + m) (canonP d (s.1 + m) (toLPf (hP d W V s.1 τ K m X))).T r =
      (hP d W V s.1 τ K m X).R r := by
    intro X r hr
    rw [derR_box W V _ _ _ (canon_boxT _ _) r hr]
    exact inv_derR hd W V _ _ _ _ _ _ _ (hP_inv hd W V hW hV s.1 τ K hτ m X).1 (hP_R_sup V W hV _ _ _ m X) r hr
  unfold nmergeStep
  refine canonP_ext _ _ _ ?_ ?_
  · simp only [toLPf, hP]
    rw [hc0, hc1, hP_Q]
    refine mergeT_congr W V _ _ _ _ _ _ _ _ (boxT_trans (canon_boxT _ _) t0) (boxT_trans (canon_boxT _ _) t1)
  · simp only [toLPf, hP]
    rw [hc0, hc1]
    exact mergeL_congr W V _ _ _ _ _ _ _ _ _ _ _
      (fun r hr => (hR X0 r hr).trans (congrFun r0 r)) (fun r hr => (hR X1 r hr).trans (congrFun r1 r))
      (boxL_trans (canon_boxL _ _) l0) (boxL_trans (canon_boxL _ _) l1)

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_nmn -/
section

/-! # Corollary 6.16, part 16: `NMerge` — the honest parent node proof from its children -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS

section
variable (d : ℕ)

/-- The input commitments recomputed by the verifier along a chain. -/
def chainC (W V : Mat) : Mat → List (Step × ℕ) → List LPf → List Mat
  | Cin, (s, m) :: ss, π :: πs => Cin :: chainC W V (unvec d (derY d W V (s.1 + m) π.L)) ss πs
  | _, _, _ => []

/-- The canonical honest layer proofs along a chain. -/
def hcan (W V : Mat) : List (Step × ℕ) → Vec → List LPf
  | [], _ => []
  | (s, m) :: ss, X => canonP d (s.1 + m) (toLPf (hP d W V s.1 (tauOf s.2) s.2.length m X)) :: hcan W V ss (bwS d s X)

/-- The honest input commitments along a chain. -/
def comsH (W : Mat) : List (Step × ℕ) → Vec → List Mat
  | [], _ => []
  | (s, m) :: ss, X => com d W (s.1 + m) X :: comsH W ss (bwS d s X)

/-- Merging two lists of stored layer proofs step by step. -/
def mergedList (W V : Mat) : List (Step × ℕ) → List Mat → List Mat → List LPf → List LPf → List LPf
  | (s, m) :: ss, c0 :: cs0, c1 :: cs1, π0 :: πs0, π1 :: πs1 =>
    nmergeStep d W V (s.1 + m) (hQ d W V s.1 (tauOf s.2) s.2.length m) c0 c1 π0 π1 :: mergedList W V ss cs0 cs1 πs0 πs1
  | _, _, _, _, _ => []

/-- **`NMerge`** for the node `(h + 1, K)`: merge the children's proofs for levels `0..h` and prove the
combining circuit at height `h + 1` on the children's outputs. -/
def nmergeNode (W V : Mat) (C : RTC) (h K : ℕ) (y0 y1 : List Bool) (πs0 πs1 : List LPf) : List LPf :=
  mergedList d W V (levsM d C h)
      (chainC d W V (icom d W C.p (2 * K) h) (levsM d C h) πs0)
      (chainC d W V (icom d W C.p (2 * K + 1) h) (levsM d C h) πs1) πs0 πs1 ++
    hcan d W V ((lev d C (h + 1)).map (fun s => (s, 0))) (cat2 (L0 d) (ew y0) (ew y1))

end

section
variable {d : ℕ}

theorem derY_box (W V : Mat) (g : ℕ) (L L' : ℕ → Mat) (h : BoxEqL (d := d) g L L') (hd : 0 < d) :
    ∀ r < d * d, derY d W V g L r = derY d W V g L' r := by
  intro r hr; simp only [derY, mm]; congr 1
  exact sum_congr rfl (fun l hl => by rw [h r hr l (mem_range.1 hl) 0 hd])

theorem chainC_hcan (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (hV : Sup d (mC d) V) :
    ∀ (ss : List (Step × ℕ)) (M : ℕ) (X : Vec), ConsTo M ss 0 → (∀ s ∈ ss, StepOK d s.1) →
      chainC d W V (com d W M X) ss (hcan d W V ss X) = comsH d W ss X
  | [], M, X, _, _ => by simp [chainC, hcan, comsH]
  | (s, m) :: ss, M, X, hc, hok => by
    obtain ⟨hM, hc'⟩ := hc
    subst hM
    have hs := hok (s, m) (by simp)
    have hτ : ∀ k < s.2.length, (tauOf s.2 k).1 < len d s.1 ∧ (tauOf s.2 k).2.1 < len d s.1 :=
      fun k hk => ⟨(hs _ (mem_tauOf _ k hk)).1, (hs _ (mem_tauOf _ k hk)).2.1⟩
    obtain ⟨hI, hy⟩ := hP_inv hd W V hW hV s.1 (tauOf s.2) s.2.length hτ m X
    simp only [chainC, hcan, comsH, List.cons.injEq, true_and]
    have hnext : unvec d (derY d W V (s.1 + m) (canonP d (s.1 + m) (toLPf (hP d W V s.1 (tauOf s.2) s.2.length m X))).L) =
        com d W m (bwS d s X) := by
      rw [show unvec d (derY d W V (s.1 + m) (canonP d (s.1 + m) (toLPf (hP d W V s.1 (tauOf s.2) s.2.length m X))).L) =
          unvec d (vecM d (com d W m (bw d s.1 (tauOf s.2) s.2.length X))) by
        funext ρ ν; simp only [unvec]; split_ifs with hρν
        · rw [derY_box W V _ _ _ (canon_boxL _ _) hd _ (by nlinarith)]
          simp only [toLPf]
          rw [inv_derY hd W V _ _ _ _ _ _ _ hI _ (by nlinarith), hy _ (by nlinarith)]
        · rfl]
      rw [unvec_vecM _ (com_sup hd W hW m _)]; rfl
    rw [hnext]
    exact chainC_hcan hd W V hW hV ss m _ hc' (fun s' hs' => hok s' (by simp [hs']))

/-- Merging honest children chains gives the parent's chain (levels `0..h`). -/
theorem merged_honest (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (hV : Sup d (mC d) V) :
    ∀ (ss : List (Step × ℕ)) (M M' : ℕ) (XP X0 X1 : Vec), ConsTo M ss M' → (∀ s ∈ ss, StepOK d s.1) →
      HalfRel d M XP X0 X1 →
      mergedList d W V ss (comsH d W ss X0) (comsH d W ss X1) (hcan d W V ss X0) (hcan d W V ss X1) =
        hcan d W V (ss.map (fun sm => (sm.1, sm.2 + 1))) XP
  | [], _, _, _, _, _, _, _, _ => by simp [mergedList, hcan, comsH]
  | (s, m) :: ss, M, M', XP, X0, X1, hc, hok, hh => by
    obtain ⟨hM, hc'⟩ := hc
    subst hM
    have hs := hok (s, m) (by simp)
    simp only [comsH, hcan, mergedList, List.map_cons]
    rw [merge_step_honest hd W V hW hV s hs m XP X0 X1 hh,
      merged_honest hd W V hW hV ss m M' _ _ _ hc' (fun s' hs' => hok s' (by simp [hs']))
        (bwS_half hd s hs m XP X0 X1 hh)]
    rfl

/-- Honest proofs depend only on the input where it is read. -/
theorem hcan_congr (hd : 0 < d) (W V : Mat) :
    ∀ (ss : List (Step × ℕ)) (M : ℕ) (X X' : Vec), ConsTo M ss 0 → (∀ s ∈ ss, StepOK d s.1) →
      (∀ l < len d M, X l = X' l) → hcan d W V ss X = hcan d W V ss X'
  | [], _, _, _, _, _, _ => rfl
  | (s, m) :: ss, M, X, X', hc, hok, hx => by
    obtain ⟨hM, hc'⟩ := hc
    subst hM
    have hs := hok (s, m) (by simp)
    have hτ : ∀ k < s.2.length, (tauOf s.2 k).1 < len d s.1 ∧ (tauOf s.2 k).2.1 < len d s.1 :=
      fun k hk => ⟨(hs _ (mem_tauOf _ k hk)).1, (hs _ (mem_tauOf _ k hk)).2.1⟩
    obtain ⟨-, -, -, ht, hl⟩ := hP_congr hd W V s.1 (tauOf s.2) s.2.length hτ m X X' hx
    simp only [hcan]
    congr 1
    · exact canonP_ext _ _ _ ht hl
    · refine hcan_congr hd W V ss m _ _ hc' (fun s' hs' => hok s' (by simp [hs'])) (fun l hl' => ?_)
      exact (bwS_half hd s hs m X X' (vsh (len d (s.1 + m)) X) ⟨hx, fun l _ => rfl⟩).1 l hl'

theorem hcan_append (W V : Mat) : ∀ (A B : List (Step × ℕ)) (X : Vec),
    hcan d W V (A ++ B) X = hcan d W V A X ++ hcan d W V B (runS d (A.map Prod.fst) X)
  | [], B, X => rfl
  | (s, m) :: A, B, X => by
    simp only [List.cons_append, hcan, List.map_cons, runS_cons, List.cons.injEq, true_and]
    exact hcan_append W V A B _

theorem levsM_succ (C : RTC) (h : ℕ) :
    levsM d C (h + 1) = (levsM d C h).map (fun sm => (sm.1, sm.2 + 1)) ++ (lev d C (h + 1)).map (fun s => (s, 0)) := by
  unfold levsM
  rw [List.range_succ (n := h + 1), List.flatMap_append, List.flatMap_singleton, Nat.sub_self, List.map_flatMap]
  congr 1
  refine List.flatMap_congr (fun k hk => ?_)
  rw [List.mem_range] at hk
  simp only [List.map_map, Function.comp_def]
  congr 1; funext s'; congr 1; omega

theorem consTo_levsM (hd : 0 < d) (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (h K : ℕ) (hh : h ≤ C.p) :
    ConsTo h (levsM d C h) 0 ∧ ∀ s ∈ levsM d C h, StepOK d s.1 := by
  obtain ⟨c1, o1, -⟩ := node_chain hd C hC hL h K hh h le_rfl
  rw [Nat.sub_self] at c1
  exact ⟨c1, o1⟩

/-- **`NMerge` is correct on honest children** (Lemma "node-records", merges). -/
theorem node_merge_honest (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (hV : Sup d (mC d) V)
    (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (h K : ℕ) (hh : h + 1 ≤ C.p) :
    nmergeNode d W V C h K (C.nodeVal h (bitsBE (C.p - h) (2 * K))) (C.nodeVal h (bitsBE (C.p - h) (2 * K + 1)))
      (hcan d W V (levsM d C h) (inp d C.p (2 * K) h)) (hcan d W V (levsM d C h) (inp d C.p (2 * K + 1) h)) =
    hcan d W V (levsM d C (h + 1)) (inp d C.p K (h + 1)) := by
  have hp : C.p < L0 d := by
    have : C.leaf.size ≤ C.size := by simp [RTC.size]
    simp only [Circuit.size] at this; rw [← hC.2.2.1]; omega
  obtain ⟨ch, oh⟩ := consTo_levsM hd C hC hL h (2 * K) (by omega)
  obtain ⟨ch1, oh1⟩ := consTo_levsM hd C hC hL (h + 1) K hh
  have hfst : ((levsM d C h).map (fun sm => (sm.1, sm.2 + 1))).map Prod.fst = levs d C h := by
    rw [List.map_map]; exact levsMk_fst C h h
  have e1 : chainC d W V (icom d W C.p (2 * K) h) (levsM d C h) (hcan d W V (levsM d C h) (inp d C.p (2 * K) h)) =
      comsH d W (levsM d C h) (inp d C.p (2 * K) h) := by
    rw [← icom_eq hd W C.p (2 * K) h hp]; exact chainC_hcan hd W V hW hV _ h _ ch oh
  have e2 : chainC d W V (icom d W C.p (2 * K + 1) h) (levsM d C h) (hcan d W V (levsM d C h) (inp d C.p (2 * K + 1) h)) =
      comsH d W (levsM d C h) (inp d C.p (2 * K + 1) h) := by
    rw [← icom_eq hd W C.p (2 * K + 1) h hp]; exact chainC_hcan hd W V hW hV _ h _ ch oh
  have e3 := merged_honest hd W V hW hV _ h 0 _ _ _ ch oh (inp_half hd C.p K h)
  have hsplit : ∀ s ∈ (lev d C (h + 1)).map (fun s => (s, 0)), StepOK d s.1 := by
    intro s hs; rw [levsM_succ] at oh1; exact oh1 s (List.mem_append_right _ hs)
  have hcons : ConsTo 1 ((lev d C (h + 1)).map (fun s => (s, 0))) 0 := by
    have hlev : lev d C (h + 1) = (1, firstLayer (L0 d) (C.width h)) :: (circLayers (C.combAt (h + 1))).map (fun l => (0, l)) := by
      simp [lev]
    rw [hlev, List.map_cons, List.map_map]
    exact ⟨rfl, by simpa [Function.comp_def] using consTo_zero 0 (circLayers (C.combAt (h + 1)))⟩
  have e4 : hcan d W V ((lev d C (h + 1)).map (fun s => (s, 0)))
      (cat2 (L0 d) (ew (C.nodeVal h (bitsBE (C.p - h) (2 * K)))) (ew (C.nodeVal h (bitsBE (C.p - h) (2 * K + 1))))) =
      hcan d W V ((lev d C (h + 1)).map (fun s => (s, 0))) (runS d (levs d C h) (inp d C.p K (h + 1))) := by
    refine hcan_congr hd W V _ 1 _ _ hcons hsplit (fun l hl => ?_)
    have te := tree_eval hd C hC hL (h + 1) K hh h (by omega)
    rw [show h + 1 - h = 1 by omega, pow_one] at te
    have hl' : l < 2 * L0 d := by simp [len] at hl; omega
    have hL0 := L0_pos hd
    have := te (l / L0 d) (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hl')) (l % L0 d) (Nat.mod_lt _ hL0)
    rw [Nat.div_add_mod'] at this
    rw [this]
    simp only [nodeBlk, cat2]
    by_cases h0 : l < L0 d
    · rw [if_pos h0, Nat.div_eq_of_lt h0, Nat.mod_eq_of_lt h0, mul_comm K 2, add_zero]
    · rw [if_neg h0]
      have e1 : l / L0 d = 1 := by
        rw [Nat.div_eq_iff (L0_pos hd)]; constructor <;> omega
      have e2 : l % L0 d = l - L0 d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [e1, e2, mul_comm K 2]
  calc nmergeNode d W V C h K (C.nodeVal h (bitsBE (C.p - h) (2 * K))) (C.nodeVal h (bitsBE (C.p - h) (2 * K + 1)))
        (hcan d W V (levsM d C h) (inp d C.p (2 * K) h)) (hcan d W V (levsM d C h) (inp d C.p (2 * K + 1) h))
      = hcan d W V ((levsM d C h).map (fun sm => (sm.1, sm.2 + 1))) (inp d C.p K (h + 1)) ++
          hcan d W V ((lev d C (h + 1)).map (fun s => (s, 0))) (runS d (levs d C h) (inp d C.p K (h + 1))) := by
        unfold nmergeNode; rw [e1, e2, e3, e4]
    _ = hcan d W V (levsM d C (h + 1)) (inp d C.p K (h + 1)) := by
        rw [levsM_succ, hcan_append, hfst]

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_front -/
section

/-! # Corollary 6.16, part 17: the frontier state and `Update` (Construction "mfc-frontier")

Slot `h ≤ p` holds the node proof of the node `(h, t / 2^h − 1)` when bit `h` of `t` is set; at
`t = 2^p` only the root slot `p` is occupied. `Update` adds the leaf `t` and carries it upward,
merging with every occupied slot (binary increment). -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS

/-- A node proof: claimed output and stored layer proofs. -/
structure NP where
  y : List Bool
  πs : List LPf

/-- Bit `h` of `t`. -/
def bit (t h : ℕ) : Bool := decide (t / 2 ^ h % 2 = 1)

section
variable (d : ℕ)

/-- The honest node proof of `(h, K)`. -/
def hnode (W V : Mat) (C : RTC) (h K : ℕ) : NP :=
  ⟨C.nodeVal h (bitsBE (C.p - h) K), hcan d W V (levsM d C h) (inp d C.p K h)⟩

/-- The honest slots after `t` updates. -/
def slotsH (W V : Mat) (C : RTC) (t : ℕ) : List (Option NP) :=
  (List.range (C.p + 1)).map (fun h => if bit t h then some (hnode d W V C h (t / 2 ^ h - 1)) else none)

/-- `NMerge` on node proofs (the parent `(h + 1, K)`). -/
def mergeNP (W V : Mat) (C : RTC) (h K : ℕ) (L R : NP) : NP :=
  ⟨(C.combAt (h + 1)).eval (L.y ++ R.y), nmergeNode d W V C h K L.y R.y L.πs R.πs⟩

/-- The carry loop of `Update`, from slot `h` on. -/
def go (W V : Mat) (C : RTC) (t : ℕ) : ℕ → Option NP → List (Option NP) → List (Option NP)
  | _, _, [] => []
  | h, some P, some L :: ss => none :: go W V C t (h + 1) (some (mergeNP d W V C h ((t + 1) / 2 ^ (h + 1) - 1) L P)) ss
  | h, some P, none :: ss => some P :: go W V C t (h + 1) none ss
  | h, none, s :: ss => s :: go W V C t (h + 1) none ss

/-- **`Update`** on the slots at time `t < 2^p`. -/
def upd (W V : Mat) (C : RTC) (t : ℕ) (slots : List (Option NP)) : List (Option NP) :=
  go d W V C t 0 (some (hnode d W V C 0 t)) slots

end

section
variable {d : ℕ}

theorem bit_def (t h : ℕ) : bit t h = true ↔ t / 2 ^ h % 2 = 1 := by simp [bit]

/-- Binary increment facts, with `t + 1 = 2^h c`. -/
theorem inc_facts (t h : ℕ) (hdiv : 2 ^ h ∣ t + 1) :
    (bit t h = true → 2 ^ (h + 1) ∣ t + 1 ∧ bit (t + 1) h = false ∧
        2 * ((t + 1) / 2 ^ (h + 1) - 1) = t / 2 ^ h - 1 ∧ 2 * ((t + 1) / 2 ^ (h + 1) - 1) + 1 = (t + 1) / 2 ^ h - 1) ∧
    (bit t h = false → ¬ 2 ^ (h + 1) ∣ t + 1 ∧ bit (t + 1) h = true) := by
  obtain ⟨c, hc⟩ := hdiv
  have hp : 0 < 2 ^ h := by positivity
  have hc1 : 1 ≤ c := by rcases c with _ | c <;> simp_all
  have e1 : (t + 1) / 2 ^ h = c := by rw [hc, Nat.mul_div_cancel_left _ hp]
  have e2 : t / 2 ^ h = c - 1 := by
    rw [Nat.div_eq_iff hp]; constructor
    · have : (c - 1) * 2 ^ h ≤ c * 2 ^ h - 1 := by
        rw [Nat.sub_mul, one_mul]; have : 1 ≤ 2 ^ h := hp; omega
      rw [mul_comm] at hc; omega
    · rw [mul_comm] at hc
      have h3 : c * 2 ^ h = (c - 1) * 2 ^ h + 2 ^ h := by
        conv_lhs => rw [show c = (c - 1) + 1 by omega]
        ring
      omega
  simp only [bit_def, e2, Bool.eq_false_iff, ne_eq, bit_def, e1]
  constructor
  · intro hb
    have hev : c % 2 = 0 := by omega
    obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' := ⟨c / 2, by omega⟩
    refine ⟨⟨c', by rw [hc, pow_succ]; ring⟩, by omega, ?_, ?_⟩
    · rw [hc, pow_succ, show 2 ^ h * (2 * c') = c' * (2 ^ h * 2) by ring, Nat.mul_div_cancel _ (by positivity)]; omega
    · rw [hc, pow_succ, show 2 ^ h * (2 * c') = c' * (2 ^ h * 2) by ring, Nat.mul_div_cancel _ (by positivity)]; omega
  · intro hb
    refine ⟨?_, by omega⟩
    rintro ⟨c', hc'⟩
    rw [hc, pow_succ] at hc'
    have : c = 2 * c' := by
      have h2 : 2 ^ h * c = 2 ^ h * (2 * c') := by rw [hc']; ring
      exact Nat.eq_of_mul_eq_mul_left hp h2
    omega

theorem noinc_facts (t h : ℕ) (hdiv : ¬ 2 ^ h ∣ t + 1) :
    ¬ 2 ^ (h + 1) ∣ t + 1 ∧ (t + 1) / 2 ^ h = t / 2 ^ h := by
  have hp : 0 < 2 ^ h := by positivity
  refine ⟨fun h' => hdiv (Nat.dvd_trans (pow_dvd_pow 2 (Nat.le_succ h)) h'), ?_⟩
  have hmod : (t + 1) % 2 ^ h ≠ 0 := fun h0 => hdiv (Nat.dvd_of_mod_eq_zero h0)
  rw [Nat.succ_div]; rw [if_neg]; · simp
  rintro ⟨k, hk⟩; exact hmod (by rw [hk]; simp)

theorem slotsH_drop (W V : Mat) (C : RTC) (t h : ℕ) (hh : h ≤ C.p) :
    (slotsH d W V C t).drop h =
      (if bit t h then some (hnode d W V C h (t / 2 ^ h - 1)) else none) :: (slotsH d W V C t).drop (h + 1) := by
  have hl : h < (slotsH d W V C t).length := by simp [slotsH]; omega
  rw [List.drop_eq_getElem_cons hl]
  simp [slotsH]

theorem slotsH_drop_end (W V : Mat) (C : RTC) (t : ℕ) : (slotsH d W V C t).drop (C.p + 1) = [] := by
  simp [slotsH]

theorem nodeVal_succ (C : RTC) (h K : ℕ) (hh : h + 1 ≤ C.p) :
    C.nodeVal (h + 1) (bitsBE (C.p - (h + 1)) K) =
      (C.combAt (h + 1)).eval (C.nodeVal h (bitsBE (C.p - h) (2 * K)) ++ C.nodeVal h (bitsBE (C.p - h) (2 * K + 1))) := by
  have e : C.p - h = (C.p - (h + 1)) + 1 := by omega
  have h0 := bitsBE_snoc (C.p - (h + 1)) K 0 (by norm_num)
  have h1 := bitsBE_snoc (C.p - (h + 1)) K 1 (by norm_num)
  rw [add_zero] at h0
  rw [e, h0, h1]
  rfl

/-- The carry loop maps the honest slots at `t` to those at `t + 1`. -/
theorem go_spec (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (hV : Sup d (mC d) V)
    (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (t : ℕ) (ht : t < 2 ^ C.p) :
    ∀ n h, h + n = C.p + 1 →
      go d W V C t h (if 2 ^ h ∣ t + 1 then some (hnode d W V C h ((t + 1) / 2 ^ h - 1)) else none)
        ((slotsH d W V C t).drop h) = (slotsH d W V C (t + 1)).drop h
  | 0, h, hn => by
    rw [show h = C.p + 1 by omega, slotsH_drop_end, slotsH_drop_end]; cases (if 2 ^ (C.p + 1) ∣ t + 1 then _ else _) <;> rfl
  | n + 1, h, hn => by
    have hh : h ≤ C.p := by omega
    rw [slotsH_drop W V C t h hh, slotsH_drop W V C (t + 1) h hh]
    have ih := go_spec hd W V hW hV C hC hL t ht n (h + 1) (by omega)
    by_cases hdiv : 2 ^ h ∣ t + 1
    · obtain ⟨f1, f2⟩ := inc_facts t h hdiv
      rw [if_pos hdiv]
      by_cases hb : bit t h = true
      · obtain ⟨d1, d2, d3, d4⟩ := f1 hb
        rw [if_pos hb, d2]
        simp only [go, Bool.false_eq_true, if_false]
        congr 1
        have hlt : h + 1 ≤ C.p := by
          by_contra hcon
          have hb' : t / 2 ^ h % 2 = 1 := (bit_def t h).1 hb
          have : 1 ≤ t / 2 ^ h := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hb'; simp at hb')
          have : 2 ^ h ≤ t := by rwa [Nat.le_div_iff_mul_le (by positivity), one_mul] at this
          have : 2 ^ C.p ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hm : mergeNP d W V C h ((t + 1) / 2 ^ (h + 1) - 1) (hnode d W V C h (t / 2 ^ h - 1))
            (hnode d W V C h ((t + 1) / 2 ^ h - 1)) = hnode d W V C (h + 1) ((t + 1) / 2 ^ (h + 1) - 1) := by
          simp only [mergeNP, hnode]
          rw [← d3, ← d4, nodeVal_succ C h _ hlt, node_merge_honest hd W V hW hV C hC hL h _ hlt]
        rw [if_pos d1] at ih
        rw [hm]; exact ih
      · rw [Bool.not_eq_true] at hb
        obtain ⟨e1, e2⟩ := f2 hb
        rw [if_neg (by simp [hb]), e2, if_pos rfl]
        simp only [go]
        congr 1
        rw [if_neg e1] at ih
        exact ih
    · obtain ⟨e1, e2⟩ := noinc_facts t h hdiv
      rw [if_neg hdiv]
      have hbit : bit (t + 1) h = bit t h := by simp only [bit, e2]
      rw [hbit, e2]
      simp only [go]
      congr 1
      rw [if_neg e1] at ih
      exact ih

/-- **`Update` is correct on honest states** (Theorem "mfc-uus", completeness, induction step). -/
theorem upd_honest (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (hV : Sup d (mC d) V)
    (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (t : ℕ) (ht : t < 2 ^ C.p) :
    upd d W V C t (slotsH d W V C t) = slotsH d W V C (t + 1) := by
  have := go_spec hd W V hW hV C hC hL t ht (C.p + 1) 0 (by omega)
  simpa [upd] using this

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_vs -/
section

/-! # Corollary 6.16, part 18: verifying states; completeness and uniqueness of states -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS

section
variable (d : ℕ)

/-- A stored layer proof list is canonical for its steps. -/
def Canon (ss : List (Step × ℕ)) (πs : List LPf) : Prop :=
  List.Forall₂ (fun sm π => canonP d (sm.1.1 + sm.2) π = π) ss πs

/-- **The state verifier** on slots at time `t`. -/
def vslots (W V : Mat) (B : ℕ) (C : RTC) (t : ℕ) (S : List (Option NP)) : Prop :=
  t ≤ 2 ^ C.p ∧ S.length = C.p + 1 ∧
  ∀ h ≤ C.p, (S.getD h none = none ↔ bit t h = false) ∧
    ∀ P, S.getD h none = some P → Canon d (levsM d C h) P.πs ∧ nver d W V B C h (t / 2 ^ h - 1) P.y P.πs

end

section
variable {d : ℕ}

theorem acc_eqP (W V : Mat) (g : ℕ) (Cin : Mat) (Q : ℕ → ℕ → ℕ → Mat) (π π' : LPf) (h : EqP d π π')
    (hA : Acc d W V g Cin Q π.T π.L) : Acc d W V g Cin Q π'.T π'.L := by
  have hR : ∀ r < d * d, derR d W V g π.T r = derR d W V g π'.T r := by
    intro r hr; funext i j; simp only [derR]; split_ifs
    · rw [sum_congr rfl (fun μ hμ => h.1 r hr μ (mem_range.1 hμ) μ (mem_range.1 hμ))]
    · rfl
  have hY : ∀ r < d * d, derY d W V g π.L r = derY d W V g π'.L r := by
    intro r hr; simp only [derY, h.2 r hr]
  intro r hr
  obtain ⟨a1, a2⟩ := hA r hr
  refine ⟨fun μ hμ ν hν i hi j hj => ?_, fun i hi j hj => ?_⟩
  · rw [← h.1 r hr μ hμ ν hν, ← hR r hr]; exact a1 μ hμ ν hν i hi j hj
  · rw [← h.2 r hr, ← hR r hr, ← hY r hr]; exact a2 i hi j hj

theorem unvec_derY_eqP (W V : Mat) (g : ℕ) (π π' : LPf) (h : EqP d π π') :
    unvec d (derY d W V g π.L) = unvec d (derY d W V g π'.L) := derY_eqP W V g π π' h

/-- Acceptance only depends on the stored box values, given validity of the new proofs. -/
theorem chainOK_congr (W V : Mat) (B : ℕ) :
    ∀ (ss : List (Step × ℕ)) (Cin : Mat) (πs πs' : List LPf) (Cout : Mat),
      chainOK d W V B Cin ss πs Cout → List.Forall₂ (EqP d) πs πs' →
      List.Forall₂ (fun sm π => ValidP d B (sm.1.1 + sm.2) π) ss πs' → chainOK d W V B Cin ss πs' Cout
  | [], _, [], [], _, h, _, _ => h
  | (s, m) :: ss, Cin, π :: πs, π' :: πs', Cout, h, he, hv => by
    obtain ⟨_, a, c⟩ := h
    obtain ⟨he1, he2⟩ := List.forall₂_cons.1 he
    obtain ⟨hv1, hv2⟩ := List.forall₂_cons.1 hv
    refine ⟨hv1, acc_eqP W V _ _ _ _ _ he1 a, ?_⟩
    rw [← unvec_derY_eqP W V _ π π' he1]
    exact chainOK_congr W V B ss _ πs πs' Cout c he2 hv2
  | [], _, [], _ :: _, _, _, he, _ => by simp at he
  | [], _, _ :: _, _, _, h, _, _ => by simp [chainOK] at h
  | _ :: _, _, [], _, _, h, _, _ => by simp [chainOK] at h
  | _ :: _, _, _ :: _, [], _, _, he, _ => by simp at he

theorem hcan_eqP_hprfs (W V : Mat) : ∀ (ss : List (Step × ℕ)) (X : Vec),
    List.Forall₂ (EqP d) (hprfs d W V ss X) (hcan d W V ss X)
  | [], _ => List.Forall₂.nil
  | (s, m) :: ss, X => by
    refine List.Forall₂.cons ⟨fun r hr μ hμ ν hν => ?_, fun r hr => ?_⟩ (hcan_eqP_hprfs W V ss _)
    · funext i j; simp [canonP, trunc, toLPf, hr, hμ, hν]
    · funext i j; simp [canonP, trunc, toLPf, hr]

theorem hcan_valid (W V : Mat) (B : ℕ) : ∀ (ss : List (Step × ℕ)) (X : Vec) (Cin Cout : Mat),
    chainOK d W V B Cin ss (hprfs d W V ss X) Cout →
    List.Forall₂ (fun sm π => ValidP d B (sm.1.1 + sm.2) π) ss (hcan d W V ss X)
  | [], _, _, _, _ => List.Forall₂.nil
  | (s, m) :: ss, X, Cin, Cout, h => by
    obtain ⟨⟨_, _, b1, b2⟩, _, c⟩ := h
    refine List.Forall₂.cons ⟨fun r μ ν i j hij => ?_, fun r i j hij => ?_, fun r μ ν i j => ?_, fun r i j => ?_⟩
      (hcan_valid W V B ss _ _ Cout c)
    · dsimp only at hij ⊢; simp only [canonP]; rw [if_neg (by omega)]
    · dsimp only at hij ⊢; simp only [canonP]; rw [if_neg (by omega)]
    · simp only [canonP]; split_ifs with hh
      · have := b1 r μ ν i j; simp only [hprfs, trunc, hh.2.2.2.1, hh.2.2.2.2, and_self, if_true] at this; exact this
      · simp
    · simp only [canonP]; split_ifs with hh
      · have := b2 r i j; simp only [hprfs, trunc, hh.2.1, hh.2.2, and_self, if_true] at this; exact this
      · simp

theorem hcan_canon (W V : Mat) : ∀ (ss : List (Step × ℕ)) (X : Vec), Canon d ss (hcan d W V ss X)
  | [], _ => List.Forall₂.nil
  | (s, m) :: ss, X => by
    refine List.Forall₂.cons ?_ (hcan_canon W V ss _)
    simp only [hcan, canonP, LPf.mk.injEq]
    constructor
    · funext r μ ν i j; split_ifs <;> simp_all
    · funext r i j; split_ifs <;> simp_all

/-- **Verification accepts honest node proofs** (stored, canonical form). -/
theorem nver_hnode (hd : 0 < d) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V)
    (hW : Bin W) (hV : Bin V) (B : ℕ) (C : RTC) (h K : ℕ) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (hh : h ≤ C.p)
    (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * h + 1) ≤ B) :
    nver d W V B C h K (hnode d W V C h K).y (hnode d W V C h K).πs := by
  obtain ⟨hy, hc⟩ := node_complete' hd W V hWs hVs hW hV B C h K hC hL hh hB
  exact ⟨hy, chainOK_congr W V B _ _ _ _ _ hc (hcan_eqP_hprfs W V _ _) (hcan_valid W V B _ _ _ _ hc)⟩

/-- **Verification accepts honest states** (completeness). -/
theorem vslots_honest (hd : 0 < d) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V)
    (hW : Bin W) (hV : Bin V) (B : ℕ) (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d)
    (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B) (t : ℕ) (ht : t ≤ 2 ^ C.p) :
    vslots d W V B C t (slotsH d W V C t) := by
  refine ⟨ht, by simp [slotsH], fun h hh => ⟨?_, fun P hP => ?_⟩⟩
  · simp only [slotsH, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show h < C.p + 1 by omega),
      Option.map_some, Option.getD_some]
    cases bit t h <;> simp
  · simp only [slotsH, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show h < C.p + 1 by omega),
      Option.map_some, Option.getD_some] at hP
    split_ifs at hP
    cases hP
    exact ⟨hcan_canon W V _ _, nver_hnode hd W V hWs hVs hW hV B C h _ hC hL hh
      (hB.trans' (Nat.pow_le_pow_right (Nat.one_le_pow _ _ ((Sz_facts hd _).2.2.2.2.2)) (by omega)))⟩

theorem canon_eqP_eq : ∀ (ss : List (Step × ℕ)) (πs πs' : List LPf), Canon d ss πs → Canon d ss πs' →
    List.Forall₂ (EqP d) πs πs' → πs = πs'
  | [], [], [], _, _, _ => rfl
  | sm :: ss, π :: πs, π' :: πs', h1, h2, he => by
    obtain ⟨c1, c1'⟩ := List.forall₂_cons.1 h1
    obtain ⟨c2, c2'⟩ := List.forall₂_cons.1 h2
    obtain ⟨e, e'⟩ := List.forall₂_cons.1 he
    rw [canon_eqP_eq ss πs πs' c1' c2' e', ← c1, ← c2]
    congr 1
    exact canonP_ext _ _ _ (fun r hr μ hμ ν hν i _ j _ => by rw [e.1 r hr μ hμ ν hν])
      (fun r hr i _ j _ => by rw [e.2 r hr])
  | [], _ :: _, _, h1, _, _ => by simp [Canon] at h1
  | [], [], _ :: _, _, h2, _ => by simp [Canon] at h2
  | _ :: _, [], _, h1, _, _ => by simp [Canon] at h1
  | _ :: _, _ :: _, [], _, h2, _ => by simp [Canon] at h2

/-- **State uniqueness** (Theorem "mfc-uus", uniqueness): two different accepted states at the same
time give a short kernel vector of `W` or `V`. -/
theorem vslots_unique (hd : 0 < d) (W V : Mat) (hV : Bin V) (B : ℕ) (hB : 1 ≤ B) (C : RTC)
    (hw : ∀ h ≤ C.p, C.width h < L0 d) (t : ℕ) (S S' : List (Option NP))
    (h1 : vslots d W V B C t S) (h2 : vslots d W V B C t S') (hne : S ≠ S') : Kern d W V (2 * B) := by
  obtain ⟨-, l1, v1⟩ := h1
  obtain ⟨-, l2, v2⟩ := h2
  have : ∃ h ≤ C.p, S.getD h none ≠ S'.getD h none := by
    by_contra hc; push_neg at hc
    apply hne
    refine List.ext_getElem (by rw [l1, l2]) (fun h hh1 hh2 => ?_)
    have := hc h (by omega)
    rwa [List.getD_eq_getElem _ _ hh1, List.getD_eq_getElem _ _ hh2] at this
  obtain ⟨h, hh, hne'⟩ := this
  obtain ⟨p1, q1⟩ := v1 h hh
  obtain ⟨p2, q2⟩ := v2 h hh
  rcases hs1 : S.getD h none with _ | P
  · rcases hs2 : S'.getD h none with _ | P'
    · rw [hs1, hs2] at hne'; exact absurd rfl hne'
    · have hn := p2.2 (p1.1 hs1); rw [hn] at hs2; cases hs2
  · rcases hs2 : S'.getD h none with _ | P'
    · have hn := p1.2 (p2.1 hs2); rw [hn] at hs1; cases hs1
    · obtain ⟨c1, n1⟩ := q1 P hs1
      obtain ⟨c2, n2⟩ := q2 P' hs2
      have hPP : P ≠ P' := fun h' => by rw [hs1, hs2, h'] at hne'; exact hne' rfl
      refine node_unique hd W V hV B hB C h _ (hw h hh) P.y P'.y P.πs P'.πs n1 n2 ?_
      by_cases hy : P.y = P'.y
      · right; intro hf
        apply hPP
        cases P; cases P'
        simp only at hy hf c1 c2 ⊢
        rw [hy, canon_eqP_eq _ _ _ c1 c2 hf]
      · exact Or.inl hy

theorem slotsH_zero (W V : Mat) (C : RTC) : slotsH d W V C 0 = List.replicate (C.p + 1) none := by
  simp [slotsH, bit, List.map_const']

theorem slotsH_root (W V : Mat) (C : RTC) :
    (slotsH d W V C (2 ^ C.p)).getD C.p none = some (hnode d W V C C.p 0) := by
  simp only [slotsH, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show C.p < C.p + 1 by omega),
    Option.map_some, Option.getD_some]
  have hb : bit (2 ^ C.p) C.p = true := by simp [bit]
  rw [if_pos hb, Nat.div_self (by positivity)]

theorem hnode_root (W V : Mat) (C : RTC) : (hnode d W V C C.p 0).y = C.output := by
  simp [hnode, RTC.output, bitsBE]

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_sis -/
section

/-! # Corollary 6.16, part 19: kernel vectors of `G⁻¹(W')` are SIS solutions (Lemma "zsis") -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS

/-- The binary matrix `G⁻¹(W')` (`d = n·k` rows; row `i·k + j` holds bit `j` of row `i`). -/
def gInv {n m q : ℕ} (k : ℕ) (Wq : Fin n → Fin m → Fin q) : Mat := fun ρ c =>
  if h : ρ / k < n ∧ c < m then (((Wq ⟨ρ / k, h.1⟩ ⟨c, h.2⟩).val / 2 ^ (ρ % k) % 2 : ℕ) : ℤ) else 0

theorem gInv_bin {n m q : ℕ} (k : ℕ) (Wq : Fin n → Fin m → Fin q) : Bin (gInv k Wq) := by
  intro i j; simp only [gInv]; split_ifs
  · norm_cast; omega
  · simp

theorem gInv_sup {n m q : ℕ} (k : ℕ) (hk : 0 < k) (Wq : Fin n → Fin m → Fin q) : Sup (n * k) m (gInv k Wq) := by
  intro i j h; simp only [gInv]; rw [dif_neg]
  rintro ⟨h1, h2⟩
  rcases h with h | h
  · have : n ≤ i / k := by rw [Nat.le_div_iff_mul_le hk]; exact h
    omega
  · omega

/-- Binary expansion. -/
theorem bin_expand : ∀ (k a : ℕ), a < 2 ^ k → (a : ℤ) = ∑ j ∈ range k, 2 ^ j * ((a / 2 ^ j % 2 : ℕ) : ℤ)
  | 0, a, h => by simp at h; simp [h]
  | k + 1, a, h => by
    have ih := bin_expand k (a / 2) (by rw [pow_succ] at h; omega)
    have e : ∀ j, a / 2 ^ (j + 1) = a / 2 / 2 ^ j := by
      intro j; rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [sum_range_succ']
    have e2 : ∀ j ∈ range k, (2 : ℤ) ^ (j + 1) * ((a / 2 ^ (j + 1) % 2 : ℕ) : ℤ) =
        2 * (2 ^ j * ((a / 2 / 2 ^ j % 2 : ℕ) : ℤ)) := by
      intro j _; rw [e j, pow_succ]; ring
    rw [sum_congr rfl e2, ← mul_sum, ← ih]
    simp only [pow_zero, Nat.div_one, one_mul]
    push_cast; omega

/-- **Lemma "zsis"**: a short nonzero integer kernel vector of `G⁻¹(W')` is an SIS solution for `W'`. -/
theorem sis_of_kernel {n m k : ℕ} (hk : 0 < k) (Wq : Fin n → Fin m → Fin (2 ^ k)) (w : ℕ → ℤ)
    (hker : ∀ ρ < n * k, ∑ c ∈ range m, gInv k Wq ρ c * w c = 0)
    (hne : ∃ c < m, w c ≠ 0) (β : ℝ) (hβ : ∀ c, ((w c).natAbs : ℝ) ≤ β) :
    IsSISSolution Wq β (fun c : Fin m => w c) := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    rw [mul_zero]
    have hrow : ∀ c : Fin m, ((Wq i c).val : ℤ) = ∑ j ∈ range k, 2 ^ j * gInv k Wq (i.val * k + j) c.val := by
      intro c
      rw [bin_expand k _ (Wq i c).isLt]
      refine sum_congr rfl (fun j hj => ?_)
      have hj := mem_range.1 hj
      have h1 : (i.val * k + j) / k = i.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hj, zero_add]
      have h2 : (i.val * k + j) % k = j := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      simp only [gInv, h1, h2, i.isLt, c.isLt, and_self, dif_pos]
    simp only [hrow, sum_mul]
    rw [sum_comm]
    refine sum_eq_zero (fun j hj => ?_)
    have hj := mem_range.1 hj
    have := hker (i.val * k + j) (by
      calc i.val * k + j < i.val * k + k := by omega
        _ = (i.val + 1) * k := by ring
        _ ≤ n * k := Nat.mul_le_mul_right _ i.isLt)
    rw [← Fin.sum_univ_eq_sum_range (fun c => gInv k Wq (i.val * k + j) c * w c) m] at this
    calc ∑ c : Fin m, 2 ^ j * gInv k Wq (i.val * k + j) c.val * w c
        = 2 ^ j * ∑ c : Fin m, gInv k Wq (i.val * k + j) c.val * w c := by rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
      _ = 0 := by rw [this, mul_zero]
  · obtain ⟨c, hc, hwc⟩ := hne
    simp only [maxNorm]
    refine lt_of_lt_of_le ?_ (Finset.le_sup (f := fun j : Fin m => (w j.val).natAbs) (Finset.mem_univ ⟨c, hc⟩))
    simpa using hwc
  · simp only [maxNorm]
    have : ∀ j ∈ (Finset.univ : Finset (Fin m)), (w j.val).natAbs ≤ ⌊β⌋₊ := fun j _ => by
      rw [Nat.le_floor_iff (le_trans (by positivity) (hβ 0))]; exact hβ j
    exact le_trans (by exact_mod_cast Finset.sup_le this) (Nat.floor_le (le_trans (by positivity) (hβ 0)))

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_par -/
section

/-! # Corollary 6.16, part 20: the parameters for `H = λ` (Lemma "params")

For `e = a / b`: `u = 2·size(λ + N + 2) + 16(a + b + 1)`, `t = 2^u`, `n = t^b` (so `n^e = t^a`),
`log q = 2 t^a`, `d = n log q`, validity threshold `B = Φ^{3λ+1}`. -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS

section
variable (a b : ℕ)

irreducible_def uP (lam Nv : ℕ) : ℕ := 2 * Nat.size (lam + Nv + 2) + 16 * (a + b + 1)
def tP (lam Nv : ℕ) : ℕ := 2 ^ uP a b lam Nv
def nP (lam Nv : ℕ) : ℕ := tP a b lam Nv ^ b
def lqP (lam Nv : ℕ) : ℕ := 2 * tP a b lam Nv ^ a
def dP (lam Nv : ℕ) : ℕ := nP a b lam Nv * lqP a b lam Nv
def BP (lam Nv : ℕ) : ℕ := (Sz (dP a b lam Nv) (L0 (dP a b lam Nv) + 4) ^ 9) ^ (3 * lam + 1)

end

section
variable {a b : ℕ}

theorem dP_eq (lam Nv : ℕ) : dP a b lam Nv = 2 ^ (uP a b lam Nv * (a + b) + 1) := by
  simp only [dP, nP, lqP, tP, ← pow_mul]
  rw [show 2 ^ (uP a b lam Nv * b) * (2 * 2 ^ (uP a b lam Nv * a)) = 2 ^ (uP a b lam Nv * b + uP a b lam Nv * a + 1) by
    rw [pow_add, pow_add]; ring]
  congr 1; ring

theorem Sz_pow2 (δ : ℕ) (hδ : 1 ≤ δ) : Sz (2 ^ δ) (L0 (2 ^ δ) + 4) ≤ 2 ^ (8 * δ + 6) := by
  have hL : L0 (2 ^ δ) = 2 ^ (2 * δ + 1) := by
    simp only [L0]; rw [show 2 * δ + 1 = 1 + δ + δ by ring, pow_add, pow_add]; ring
  have hL8 : 8 ≤ L0 (2 ^ δ) := by rw [hL]; calc 8 = 2 ^ 3 := by norm_num
                                                  _ ≤ 2 ^ (2 * δ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold Sz mC
  calc 4 * (L0 (2 ^ δ) + 4 + 1) * L0 (2 ^ δ) * 2 ^ δ * (L0 (2 ^ δ) * 2 ^ δ)
      ≤ 4 * (2 * L0 (2 ^ δ)) * L0 (2 ^ δ) * 2 ^ δ * (L0 (2 ^ δ) * 2 ^ δ) := by gcongr; omega
    _ = 2 ^ (8 * δ + 6) := by rw [hL]; rw [show 8 * δ + 6 = 3 + (2 * δ + 1) + (2 * δ + 1) + δ + (2 * δ + 1) + δ by ring]
                              simp only [pow_add]; ring

/-- The extraction bound: `m · 2B ≤ 2^{t^a}` (Lemma "params", `2 m B_thr ≤ β`). -/
theorem par_extract (ha : 1 ≤ a) (lam Nv : ℕ) :
    mC (dP a b lam Nv) * (2 * BP a b lam Nv) ≤ 2 ^ (tP a b lam Nv ^ a) := by
  set u := uP a b lam Nv with hu
  obtain ⟨X, hXd⟩ : ∃ X, X = lam + Nv + 2 := ⟨_, rfl⟩
  have huX : u = 2 * Nat.size X + 16 * (a + b + 1) := by rw [hu, uP_def, hXd]
  set A := a + b + 1
  set δ := u * (a + b) + 1 with hδ
  have hu1 : 1 ≤ u := by rw [hu, uP_def]; omega
  have hd : dP a b lam Nv = 2 ^ δ := dP_eq lam Nv
  have hm : mC (2 ^ δ) = 2 ^ (3 * δ + 1) := by simp only [mC, L0]; rw [show 3 * δ + 1 = 1 + δ + δ + δ by ring]; simp only [pow_add]; ring
  have hB : BP a b lam Nv ≤ 2 ^ ((8 * δ + 6) * (9 * (3 * lam + 1))) := by
    simp only [BP, hd, ← pow_mul]
    calc (Sz (2 ^ δ) (L0 (2 ^ δ) + 4)) ^ (9 * (3 * lam + 1)) ≤ (2 ^ (8 * δ + 6)) ^ (9 * (3 * lam + 1)) :=
          Nat.pow_le_pow_left (Sz_pow2 δ (by omega)) _
      _ = 2 ^ ((8 * δ + 6) * (9 * (3 * lam + 1))) := by rw [← pow_mul]
  -- exponent bound
  have hsz : Nat.size X ≤ X := Nat.size_le.2 (Nat.lt_two_pow_self)
  have hX : X < 2 ^ Nat.size X := Nat.lt_size_self X
  have hE : 3 * δ + 2 + (8 * δ + 6) * (9 * (3 * lam + 1)) ≤ 6894 * A ^ 2 * X ^ 2 := by
    have h1 : δ ≤ u * A := by simp only [hδ, A]; nlinarith
    have h2 : u ≤ 2 * X + 16 * A := by rw [huX]; omega
    have h3 : 3 * lam + 1 ≤ 3 * X := by rw [hXd]; omega
    have hA : 1 ≤ A := by omega
    have hX1 : 1 ≤ X := by rw [hXd]; omega
    calc 3 * δ + 2 + (8 * δ + 6) * (9 * (3 * lam + 1)) ≤ 5 * (u * A) + 14 * (u * A) * (9 * (3 * X)) := by
          gcongr <;> nlinarith
      _ ≤ 383 * (u * A) * X := by nlinarith
      _ ≤ 383 * ((2 * X + 16 * A) * A) * X := by gcongr
      _ = 766 * (A * X * X) + 6128 * (A * A * X) := by ring
      _ ≤ 766 * (A * A * X * X) + 6128 * (A * A * X * X) := by
          have hAX : A * X * X ≤ A * A * X * X := by
            calc A * X * X = A * (X * X) := by ring
              _ ≤ (A * A) * (X * X) := Nat.mul_le_mul_right _ (Nat.le_mul_self A)
              _ = A * A * X * X := by ring
          have hAAX : A * A * X ≤ A * A * X * X := Nat.le_mul_of_pos_right _ hX1
          exact Nat.add_le_add (Nat.mul_le_mul_left _ hAX) (Nat.mul_le_mul_left _ hAAX)
      _ = 6894 * A ^ 2 * X ^ 2 := by ring
  have hT : 6894 * A ^ 2 * X ^ 2 ≤ tP a b lam Nv ^ a := by
    have hA2 : A ^ 2 ≤ 2 ^ (2 * A) := by rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 2 |>.trans (by rw [← pow_mul, ← pow_mul, mul_comm])
    have hX2 : X ^ 2 ≤ 2 ^ (2 * Nat.size X) := by rw [pow_mul']; exact Nat.pow_le_pow_left hX.le 2
    calc 6894 * A ^ 2 * X ^ 2 ≤ 2 ^ 13 * 2 ^ (2 * A) * 2 ^ (2 * Nat.size X) := by gcongr; norm_num
      _ = 2 ^ (13 + 2 * A + 2 * Nat.size X) := by simp only [pow_add]
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (by rw [huX]; omega)
      _ ≤ 2 ^ (u * a) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ ha)
      _ = tP a b lam Nv ^ a := by simp only [tP, ← hu, ← pow_mul]
  rw [hd, hm]
  calc 2 ^ (3 * δ + 1) * (2 * BP a b lam Nv) ≤ 2 ^ (3 * δ + 1) * (2 * 2 ^ ((8 * δ + 6) * (9 * (3 * lam + 1)))) := by gcongr
    _ = 2 ^ (3 * δ + 2 + (8 * δ + 6) * (9 * (3 * lam + 1))) := by simp only [pow_add, pow_succ]; ring
    _ ≤ 2 ^ (tP a b lam Nv ^ a) := Nat.pow_le_pow_right (by norm_num) (hE.trans hT)

theorem tP_ge (lam Nv : ℕ) : (lam + Nv + 2) ^ 2 ≤ tP a b lam Nv := by
  have hX : lam + Nv + 2 < 2 ^ Nat.size (lam + Nv + 2) := Nat.lt_size_self _
  calc (lam + Nv + 2) ^ 2 ≤ (2 ^ Nat.size (lam + Nv + 2)) ^ 2 := Nat.pow_le_pow_left hX.le 2
    _ = 2 ^ (2 * Nat.size (lam + Nv + 2)) := by rw [← pow_mul, mul_comm]
    _ ≤ tP a b lam Nv := Nat.pow_le_pow_right (by norm_num) (by rw [uP_def]; omega)

theorem tP_pos (lam Nv : ℕ) : 1 ≤ tP a b lam Nv := by unfold tP; exact Nat.one_le_two_pow

theorem par_L0 (hb : 1 ≤ b) (lam Nv : ℕ) : Nv + 2 + lam ≤ L0 (dP a b lam Nv) := by
  have h1 := tP_ge (a := a) (b := b) lam Nv
  have h2 : tP a b lam Nv ≤ nP a b lam Nv := by
    unfold nP; calc tP a b lam Nv = tP a b lam Nv ^ 1 := (pow_one _).symm
      _ ≤ tP a b lam Nv ^ b := Nat.pow_le_pow_right (tP_pos lam Nv) hb
  have h3 : nP a b lam Nv ≤ dP a b lam Nv := by
    unfold dP; exact Nat.le_mul_of_pos_right _ (by unfold lqP; have := tP_pos (a := a) (b := b) lam Nv; positivity)
  have h4 : dP a b lam Nv ≤ L0 (dP a b lam Nv) := by
    have : 1 ≤ dP a b lam Nv := by rw [dP_eq]; exact Nat.one_le_two_pow
    unfold L0
    calc dP a b lam Nv = 1 * 1 * dP a b lam Nv := by ring
      _ ≤ 2 * dP a b lam Nv * dP a b lam Nv := Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) this) le_rfl
  have h0 : Nv + 2 + lam ≤ (lam + Nv + 2) ^ 2 := by
    rw [sq]; calc Nv + 2 + lam = (lam + Nv + 2) * 1 := by ring
      _ ≤ (lam + Nv + 2) * (lam + Nv + 2) := Nat.mul_le_mul_left _ (by omega)
  exact h0.trans (h1.trans (h2.trans (h3.trans h4)))

theorem dP_pos (lam Nv : ℕ) : 0 < dP a b lam Nv := by rw [dP_eq]; exact Nat.two_pow_pos _

/-- `n^e = t^a` exactly. -/
theorem par_rpow (hb : 0 < b) (lam Nv : ℕ) :
    ((nP a b lam Nv : ℕ) : ℝ) ^ ((a : ℝ) / b) = ((tP a b lam Nv ^ a : ℕ) : ℝ) := by
  unfold nP
  rw [Nat.cast_pow, Nat.cast_pow]
  rw [← Real.rpow_natCast (tP a b lam Nv : ℝ) b, ← Real.rpow_mul (by positivity),
    mul_div_cancel₀ _ (by positivity : (b : ℝ) ≠ 0), Real.rpow_natCast]

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_pm -/
section

/-! # Corollary 6.16, part 22: pointwise polynomial-time matrices

`PM F` : the entries `(z, i, j) ↦ F z i j` are polynomial-time. Products and sums need a range
bounded by a polynomial-time witness list. -/

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS.U6

section
variable {α : Type} [Coding α]

/-- Polynomial-time matrix family. -/
def PM (F : α → Mat) : Prop := Poly (fun z : α × ℕ × ℕ => F z.1 z.2.1 z.2.2)

/-- Polynomial-time vector family. -/
def PV (x : α → Vec) : Prop := Poly (fun z : α × ℕ => x z.1 z.2)

/-- Polynomial-time table family (indexed by `(r, μ, ν)`). -/
def PT (F : α → ℕ → ℕ → ℕ → Mat) : Prop := Poly (fun z : α × (ℕ × ℕ × ℕ) × ℕ × ℕ => F z.1 z.2.1.1 z.2.1.2.1 z.2.1.2.2 z.2.2.1 z.2.2.2)

theorem pm_i : Poly (fun z : α × ℕ × ℕ => z.2.1) := Poly.comp Poly.fst Poly.snd
theorem pm_j : Poly (fun z : α × ℕ × ℕ => z.2.2) := Poly.comp Poly.snd Poly.snd
theorem pm_z : Poly (fun z : α × ℕ × ℕ => z.1) := Poly.fst

theorem pq_z : Poly (fun p : (α × ℕ × ℕ) × ℕ => p.1.1) :=
  Poly.comp (f := fun z : α × ℕ × ℕ => z.1) (g := Prod.fst) pm_z Poly.fst
theorem pq_i : Poly (fun p : (α × ℕ × ℕ) × ℕ => p.1.2.1) :=
  Poly.comp (f := fun z : α × ℕ × ℕ => z.2.1) (g := Prod.fst) pm_i Poly.fst
theorem pq_j : Poly (fun p : (α × ℕ × ℕ) × ℕ => p.1.2.2) :=
  Poly.comp (f := fun z : α × ℕ × ℕ => z.2.2) (g := Prod.fst) pm_j Poly.fst

theorem pm_app {F : α → Mat} (hF : PM F) {β : Type} [Coding β] {g : β → α} (hg : Poly g) {i j : β → ℕ}
    (hi : Poly i) (hj : Poly j) : Poly (fun y => F (g y) (i y) (j y)) :=
  Poly.comp hF (Poly.pair hg (Poly.pair hi hj))

theorem pv_app {x : α → Vec} (hx : PV x) {β : Type} [Coding β] {g : β → α} (hg : Poly g) {i : β → ℕ}
    (hi : Poly i) : Poly (fun y => x (g y) (i y)) :=
  Poly.comp hx (Poly.pair hg hi)

theorem pm_mm {A B : α → Mat} (hA : PM A) (hB : PM B) {k : α → ℕ} (hk : Poly k)
    {L : α → List Unit} (hL : Poly L) (hb : ∀ z, k z ≤ (L z).length) :
    PM (fun z => mm (k z) (A z) (B z)) := by
  unfold PM mm
  exact sum_range_c (f := fun p : (α × ℕ × ℕ) × ℕ => A p.1.1 p.1.2.1 p.2 * B p.1.1 p.2 p.1.2.2)
    (imul_c (pm_app hA (pq_z) (pq_i) Poly.snd)
      (pm_app hB (pq_z) Poly.snd (pq_j)))
    (Poly.comp hk pm_z) (Poly.comp hL pm_z) (fun z => hb z.1)

theorem pm_vst {A B : α → Mat} (hA : PM A) (hB : PM B) {r : α → ℕ} (hr : Poly r) :
    PM (fun z => vst (r z) (A z) (B z)) := by
  unfold PM vst
  exact Poly.ite_prop (Poly.nat_lt_comp pm_i (Poly.comp hr pm_z)) hA
    (pm_app hB pm_z (sub_c pm_i (Poly.comp hr pm_z)) pm_j)

theorem pm_hst {A B : α → Mat} (hA : PM A) (hB : PM B) {c : α → ℕ} (hc : Poly c) :
    PM (fun z => hst (c z) (A z) (B z)) := by
  unfold PM hst
  exact Poly.ite_prop (Poly.nat_lt_comp pm_j (Poly.comp hc pm_z)) hA
    (pm_app hB pm_z pm_i (sub_c pm_j (Poly.comp hc pm_z)))

theorem pm_add {A B : α → Mat} (hA : PM A) (hB : PM B) : PM (fun z => A z + B z) := by
  unfold PM; simp only [Pi.add_apply]; exact iadd_c hA hB

theorem pm_neg {A : α → Mat} (hA : PM A) : PM (fun z => -A z) := by
  unfold PM; simp only [Pi.neg_apply]; exact ineg_c hA

theorem pm_sub {A B : α → Mat} (hA : PM A) (hB : PM B) : PM (fun z => A z - B z) := by
  unfold PM; simp only [Pi.sub_apply]; exact isub_c hA hB

theorem pm_sm {A : α → Mat} (hA : PM A) {c : α → ℤ} (hc : Poly c) : PM (fun z => sm (c z) (A z)) := by
  unfold PM sm; exact imul_c (Poly.comp hc pm_z) hA

theorem pm_zero : PM (fun _ : α => (0 : Mat)) := by
  unfold PM; simpa using const_c (α := α × ℕ × ℕ) (0 : ℤ)

theorem pm_idm {n : α → ℕ} (hn : Poly n) : PM (fun z => idm (n z)) := by
  unfold PM idm
  exact Poly.ite_prop (and_c (Poly.nat_eq_comp pm_i pm_j) (Poly.nat_lt_comp pm_i (Poly.comp hn pm_z)))
    (const_c 1) (const_c 0)

theorem pm_sum {F : α → ℕ → Mat} (hF : Poly (fun z : (α × ℕ) × ℕ × ℕ => F z.1.1 z.1.2 z.2.1 z.2.2))
    {n : α → ℕ} (hn : Poly n) {L : α → List Unit} (hL : Poly L) (hb : ∀ z, n z ≤ (L z).length) :
    PM (fun z => ∑ x ∈ range (n z), F z x) := by
  unfold PM
  simp only [Finset.sum_apply]
  exact sum_range_c (f := fun p : (α × ℕ × ℕ) × ℕ => F p.1.1 p.2 p.1.2.1 p.1.2.2)
    (Poly.comp hF (Poly.pair (Poly.pair (pq_z) Poly.snd)
      (Poly.pair (pq_i) (pq_j))))
    (Poly.comp hn pm_z) (Poly.comp hL pm_z) (fun z => hb z.1)

/-- Restriction of the context (precomposition). -/
theorem pm_comp {β : Type} [Coding β] {F : α → Mat} (hF : PM F) {g : β → α} (hg : Poly g) :
    PM (fun y => F (g y)) := pm_app hF (Poly.comp hg pm_z) pm_i pm_j

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_bgc -/
section

/-! # Corollary 6.16, part 23: closed form of the bidiagonal matrices `B_g` -/

namespace PPADSIS.SubexpSIS.U6

open Finset

section
variable (d : ℕ)

/-- The closed form of `B_g`: block row `a = i / d`, block column `b = c / ℓB`. -/
def bgC (W V : Mat) (g i c : ℕ) : ℤ :=
  if i / d = c / lB d ∧ c / lB d ≤ g then btop d W V (i % d) (c % lB d)
  else if i / d = c / lB d + 1 ∧ c / lB d ≤ g then bbot d (i % d) (c % lB d) else 0

end

section
variable {d : ℕ}

theorem btop_col (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (ρ c : ℕ) (hc : lB d ≤ c) : btop d W V ρ c = 0 := by
  simp only [btop]
  refine sum_eq_zero (fun ν hν => ?_)
  rw [hW ρ _ (Or.inr ?_)]; · ring
  have hm := mC_pos hd
  have : L0 d ≤ c / mC d := by rw [Nat.le_div_iff_mul_le hm]; rw [lB_eq] at hc; exact hc
  calc mC d = L0 d * d := mC_eq
    _ ≤ c / mC d * d := Nat.mul_le_mul_right _ this
    _ ≤ c / mC d * d + ν := by omega

theorem btop_row (W V : Mat) (hW : Sup d (mC d) W) (ρ c : ℕ) (hρ : d ≤ ρ) : btop d W V ρ c = 0 := by
  simp only [btop]; exact sum_eq_zero (fun ν _ => by rw [hW ρ _ (Or.inl hρ)]; ring)

theorem bbot_col (ρ c : ℕ) (hc : lB d ≤ c) : bbot d ρ c = 0 := by
  simp only [bbot]; rw [if_neg]; omega

theorem bbot_row (hd : 0 < d) (ρ c : ℕ) (hρ : d ≤ ρ) : bbot d ρ c = 0 := by
  simp only [bbot]; rw [if_neg]; intro h; have := Nat.mod_lt c hd; omega

theorem sub_div_one (i k : ℕ) (hk : 0 < k) (h : k ≤ i) : (i - k) / k = i / k - 1 ∧ (i - k) % k = i % k := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + k := ⟨i - k, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_div_right _ hk, Nat.add_mod_right]; simp

/-- **Closed form of `B_g`.** -/
theorem bg_eq (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) : ∀ g i c, bg d W V g i c = bgC d W V g i c := by
  have hlB : 0 < lB d := by rw [lB_eq]; exact Nat.mul_pos (L0_pos hd) (mC_pos hd)
  intro g
  induction g with
  | zero =>
    intro i c
    simp only [bg, vst, bgC]
    by_cases hi : i < d
    · rw [if_pos hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      by_cases hc : c < lB d
      · rw [Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc]; simp
      · rw [btop_col hd W V hW i c (by omega)]
        have : 1 ≤ c / lB d := by rw [Nat.le_div_iff_mul_le hlB]; omega
        rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_neg hi]
      obtain ⟨e1, e2⟩ := sub_div_one i d hd (by omega)
      have ha : 1 ≤ i / d := by rw [Nat.le_div_iff_mul_le hd]; omega
      by_cases hc : c < lB d
      · rw [Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc, if_neg (by omega)]
        by_cases h1 : i / d = 1
        · have h2 : i < 2 * d := (Nat.div_lt_iff_lt_mul hd).1 (by omega)
          rw [if_pos ⟨by omega, le_rfl⟩, ← e2, Nat.mod_eq_of_lt (by omega)]
        · rw [if_neg (by omega), bbot_row hd _ _ (by
            have : 1 ≤ (i - d) / d := by omega
            rwa [Nat.le_div_iff_mul_le hd, one_mul] at this)]
      · rw [bbot_col _ _ (by omega)]
        have : 1 ≤ c / lB d := by rw [Nat.le_div_iff_mul_le hlB]; omega
        rw [if_neg (by omega), if_neg (by omega)]
  | succ g ih =>
    intro i c
    simp only [bg, vst, hst]
    by_cases hi : i < d
    · rw [if_pos hi]
      simp only [bgC, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      by_cases hc : c < lB d
      · rw [if_pos hc, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc]; simp
      · rw [if_neg hc]
        have : 1 ≤ c / lB d := by rw [Nat.le_div_iff_mul_le hlB]; omega
        rw [if_neg (by omega), if_neg (by omega)]; rfl
    · rw [if_neg hi]
      obtain ⟨e1, e2⟩ := sub_div_one i d hd (by omega)
      have ha : 1 ≤ i / d := by rw [Nat.le_div_iff_mul_le hd]; omega
      by_cases hc : c < lB d
      · rw [if_pos hc]
        simp only [bgC, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc, vst]
        rw [if_neg (show ¬ (i / d = 0 ∧ 0 ≤ g + 1) by omega)]
        by_cases h1 : i - d < d
        · have h2 : i / d < 2 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
          rw [if_pos h1, if_pos ⟨by omega, by omega⟩, ← e2, Nat.mod_eq_of_lt h1]
        · have h2 : 2 ≤ i / d := by rw [Nat.le_div_iff_mul_le hd]; omega
          simp only [h1, if_false, Pi.zero_apply]
          rw [if_neg (by omega)]
      · rw [if_neg hc, ih]
        obtain ⟨f1, f2⟩ := sub_div_one c (lB d) hlB (by omega)
        have hb : 1 ≤ c / lB d := by rw [Nat.le_div_iff_mul_le hlB]; omega
        simp only [bgC, e1, e2, f1, f2]
        have k1 : (i / d - 1 = c / lB d - 1 ∧ c / lB d - 1 ≤ g) ↔ (i / d = c / lB d ∧ c / lB d ≤ g + 1) := by omega
        have k2 : (i / d - 1 = c / lB d - 1 + 1 ∧ c / lB d - 1 ≤ g) ↔ (i / d = c / lB d + 1 ∧ c / lB d ≤ g + 1) := by omega
        simp only [k1, k2]

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_column -/
section

/-! Locating a nonzero kernel column in the first nonzero block of a layer-proof difference. -/
namespace PPADSIS.SubexpSIS.U6
open Finset

/-- A nonzero column segment annihilated by the top block of the verification matrix. -/
def TopCollision (d : ℕ) (W V : Mat) (v : Vec) : Prop :=
  (∃ c < lB d, v c ≠ 0) ∧ ∀ i < d, ∑ c ∈ range (lB d), btop d W V i c * v c = 0

theorem locate_block {d g : ℕ} (hd : 0 < d) {W V D : Mat} (hW : Sup d (mC d) W)
    (hs : Sup ((g+1)*lB d) d D) (hne : D ≠ 0)
    (hk : ∀ i < (g+1)*d, ∀ j < d, mm ((g+1)*lB d) (bg d W V g) D i j = 0) :
    ∃ k ≤ g, ∃ j < d, TopCollision d W V (fun c => D (k*lB d+c) j) := by
  classical
  let P (k : ℕ) := ∃ c < lB d, ∃ j < d, D (k*lB d+c) j ≠ 0
  have hL : 0 < lB d := by rw [lB_eq]; exact Nat.mul_pos (L0_pos hd) (mC_pos hd)
  have he : ∃ k, P k := by
    by_contra! h
    apply hne
    funext i j
    by_cases hj : j < d
    · by_contra hne'
      apply h (i / lB d)
      refine ⟨i % lB d, Nat.mod_lt _ hL, j, hj, ?_⟩
      rwa [Nat.div_add_mod']
    · exact hs i j (Or.inr (by omega))
  let k := Nat.find he
  obtain ⟨c,hc,j,hj,hn⟩ := Nat.find_spec he
  change D (k*lB d+c) j ≠ 0 at hn
  have hkg : k ≤ g := by
    by_contra! h
    exact hn (hs _ _ (.inl (by nlinarith [Nat.mul_le_mul_right (lB d) h])))
  refine ⟨k,hkg,j,hj,⟨c,hc,hn⟩,?_⟩
  intro i hi
  have hz := hk (k*d+i) (by nlinarith [Nat.mul_le_mul_right d (show k+1 ≤ g+1 by omega)]) j hj
  unfold mm at hz
  rw [sum_range_mul, sum_eq_single k] at hz
  · convert hz using 1
    apply sum_congr rfl
    intro z hzm
    have hzl := mem_range.mp hzm
    rw [bg_eq hd W V hW, bgC, idx_div hi, idx_div hzl, idx_mod hi, idx_mod hzl, if_pos ⟨rfl,hkg⟩]
  · intro u hu huk
    apply sum_eq_zero
    intro z hzm
    have hzl := mem_range.mp hzm
    by_cases hu' : u < k
    · have hzero : D (u*lB d+z) j = 0 := by
        by_contra hn'
        exact Nat.find_min he hu' ⟨z,hzl,j,hj,hn'⟩
      rw [hzero, mul_zero]
    · rw [bg_eq hd W V hW, bgC, idx_div hi, idx_div hzl, if_neg (by omega), if_neg (by omega), zero_mul]
  · intro hn'
    exact False.elim (hn' (mem_range.mpr (by omega)))

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_pc -/
section

/-! # Corollary 6.16, part 24: the commitment primitives are polynomial-time (pointwise) -/

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS.U6

section
variable {α : Type} [Coding α]

theorem lift1 {β : Type} [Coding β] {f : α → β} (hf : Poly f) : Poly (fun z : α × ℕ × ℕ => f z.1) :=
  Poly.comp (f := f) (g := Prod.fst) hf Poly.fst
theorem lift2 {β : Type} [Coding β] {f : α → β} (hf : Poly f) : Poly (fun p : (α × ℕ × ℕ) × ℕ => f p.1.1) :=
  Poly.comp (f := f) (g := fun p : (α × ℕ × ℕ) × ℕ => p.1.1) hf pq_z

end

section
variable {α : Type} [Coding α] {dd : α → ℕ} (hdd : Poly dd) {L : α → List Unit} (hL : Poly L)
  (hLb : ∀ z, (dd z + 2) ^ 8 ≤ (L z).length)
include hdd hL hLb

theorem bnd_d (z : α) : dd z ≤ (L z).length := le_trans (by nlinarith [Nat.one_le_pow 7 (dd z + 2) (by omega)] : dd z ≤ (dd z + 2) ^ 8) (hLb z)
theorem bnd_m (z : α) : mC (dd z) ≤ (L z).length := by
  refine le_trans ?_ (hLb z); simp only [mC, L0]
  calc 2 * dd z * dd z * dd z ≤ (dd z + 2) * (dd z + 2) * (dd z + 2) * (dd z + 2) := by
        gcongr <;> omega
    _ = (dd z + 2) ^ 4 := by ring
    _ ≤ (dd z + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
theorem bnd_lB (z : α) : lB (dd z) ≤ (L z).length := by
  refine le_trans ?_ (hLb z); simp only [lB, mC, L0]
  calc 2 * dd z * dd z * (2 * dd z * dd z * dd z)
        ≤ (dd z + 2) * (dd z + 2) * (dd z + 2) * ((dd z + 2) * (dd z + 2) * (dd z + 2) * (dd z + 2)) := by
        gcongr <;> omega
    _ = (dd z + 2) ^ 7 := by ring
    _ ≤ (dd z + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem poly_mC : Poly (fun z => mC (dd z)) := by unfold mC L0; exact mul_c (mul_c (mul_c (const_c 2) hdd) hdd) hdd
theorem poly_L0 : Poly (fun z => L0 (dd z)) := by unfold L0; exact mul_c (mul_c (const_c 2) hdd) hdd
theorem poly_lB : Poly (fun z => lB (dd z)) := by unfold lB; exact mul_c (poly_L0 (α := α) hdd hL hLb) (poly_mC (α := α) hdd hL hLb)

theorem pm_kI {x : α → Vec} (hx : PV x) : PM (fun z => kI (dd z) (x z)) := by
  unfold PM kI
  exact Poly.ite_prop (Poly.nat_eq_comp (mod_c pm_i (lift1 hdd)) pm_j)
    (pv_app hx pm_z (div_c pm_i (lift1 hdd))) (const_c 0)

theorem pm_bcom {W : α → Mat} (hW : PM W) {x : α → Vec} (hx : PV x) : PM (fun z => bcom (dd z) (W z) (x z)) := by
  unfold bcom
  exact pm_mm hW (pm_kI hdd hL hLb hx) (poly_mC (α := α) hdd hL hLb) hL (bnd_m hdd hL hLb)

theorem pv_vecM {M : α → Mat} (hM : PM M) : PV (fun z => vecM (dd z) (M z)) := by
  unfold PV vecM
  exact pm_app hM Poly.fst (mod_c Poly.snd (Poly.comp hdd Poly.fst)) (div_c Poly.snd (Poly.comp hdd Poly.fst))

theorem pm_node {W C0 C1 : α → Mat} (hW : PM W) (h0 : PM C0) (h1 : PM C1) :
    PM (fun z => node (dd z) (W z) (C0 z) (C1 z)) := by
  unfold node
  exact pm_bcom hdd hL hLb hW (pv_vecM hdd hL hLb (pm_hst h0 h1 hdd))

theorem pm_Jb {b : α → ℕ} (hb : Poly b) : PM (fun z => Jb (dd z) (b z)) := by
  unfold PM Jb
  exact Poly.ite_prop (and_c (Poly.nat_lt_comp pm_j (lift1 hdd))
      (and_c (Poly.nat_eq_comp (div_c (div_c pm_i (lift1 hdd)) (lift1 hdd))
        (add_c (mul_c (lift1 hb) (lift1 hdd)) pm_j))
        (Poly.nat_eq_comp (mod_c (div_c pm_i (lift1 hdd)) (lift1 hdd)) (mod_c pm_i (lift1 hdd)))))
    (const_c 1) (const_c 0)

theorem pm_Hb {V : α → Mat} (hV : PM V) {b : α → ℕ} (hb : Poly b) : PM (fun z => Hb (dd z) (V z) (b z)) := by
  unfold Hb
  exact pm_mm hV (pm_Jb hdd hL hLb hb) (poly_mC (α := α) hdd hL hLb) hL (bnd_m hdd hL hLb)

theorem pm_btop {W V : α → Mat} (hW : PM W) (hV : PM V) : PM (fun z => btop (dd z) (W z) (V z)) := by
  unfold PM btop
  exact sum_range_c (f := fun p : (α × ℕ × ℕ) × ℕ =>
      W p.1.1 p.1.2.1 (p.1.2.2 / mC (dd p.1.1) * dd p.1.1 + p.2) * V p.1.1 p.2 (p.1.2.2 % mC (dd p.1.1)))
    (imul_c (pm_app hW pq_z pq_i (add_c (mul_c (div_c pq_j (lift2 (poly_mC (α := α) hdd hL hLb))) (lift2 hdd)) Poly.snd))
      (pm_app hV pq_z Poly.snd (mod_c pq_j (lift2 (poly_mC (α := α) hdd hL hLb)))))
    (lift1 hdd) (lift1 hL) (fun z => bnd_d hdd hL hLb z.1)

theorem pm_bbot : PM (fun z => bbot (dd z)) := by
  unfold PM bbot
  exact Poly.ite_prop (and_c (Poly.nat_eq_comp (div_c (div_c pm_j (lift1 hdd)) (lift1 (poly_L0 (α := α) hdd hL hLb)))
        (mod_c (div_c pm_j (lift1 hdd)) (lift1 (poly_L0 (α := α) hdd hL hLb))))
      (and_c (Poly.nat_eq_comp (mod_c pm_j (lift1 hdd)) pm_i) (Poly.nat_lt_comp pm_j (lift1 (poly_lB (α := α) hdd hL hLb)))))
    (const_c (-1)) (const_c 0)

theorem pm_bgC {W V : α → Mat} (hW : PM W) (hV : PM V) {g : α → ℕ} (hg : Poly g) :
    PM (fun z => fun i c => bgC (dd z) (W z) (V z) (g z) i c) := by
  unfold PM bgC
  have hlb := lift1 (poly_lB (α := α) hdd hL hLb)
  have hD := lift1 hdd
  have hG := lift1 hg
  exact Poly.ite_prop (and_c (Poly.nat_eq_comp (div_c pm_i hD) (div_c pm_j hlb)) (Poly.nat_le_comp (div_c pm_j hlb) hG))
    (pm_app (pm_btop hdd hL hLb hW hV) pm_z (mod_c pm_i hD) (mod_c pm_j hlb))
    (Poly.ite_prop (and_c (Poly.nat_eq_comp (div_c pm_i hD) (add_c (div_c pm_j hlb) (const_c 1))) (Poly.nat_le_comp (div_c pm_j hlb) hG))
      (pm_app (pm_bbot hdd hL hLb) pm_z (mod_c pm_i hD) (mod_c pm_j hlb)) (const_c 0))

theorem pm_bg {W V : α → Mat} (hW : PM W) (hV : PM V) {g : α → ℕ} (hg : Poly g)
    (hpos : ∀ z, 0 < dd z) (hsup : ∀ z, Sup (dd z) (mC (dd z)) (W z)) :
    PM (fun z => bg (dd z) (W z) (V z) (g z)) := by
  have e : (fun z => bg (dd z) (W z) (V z) (g z)) = fun z => fun i c => bgC (dd z) (W z) (V z) (g z) i c := by
    funext z i c; exact bg_eq (hpos z) _ _ (hsup z) _ _ _
  rw [e]; exact pm_bgC hdd hL hLb hW hV hg

theorem pm_E {μ ν : α → ℕ} (hμ : Poly μ) (hν : Poly ν) : PM (fun z => E (μ z) (ν z)) := by
  unfold PM E
  exact Poly.ite_prop (and_c (Poly.nat_eq_comp pm_i (lift1 hμ)) (Poly.nat_eq_comp pm_j (lift1 hν)))
    (const_c 1) (const_c 0)

theorem pm_cb {A : α → Mat} (hA : PM A) {i : α → ℕ} (hi : Poly i) : PM (fun z => cb (dd z) (A z) (i z)) := by
  unfold PM cb
  exact Poly.ite_prop (Poly.nat_lt_comp pm_j (lift1 hdd))
    (pm_app hA pm_z pm_i (add_c (mul_c (lift1 hi) (lift1 hdd)) pm_j)) (const_c 0)

theorem pm_zb {x : α → Vec} (hx : PV x) : PM (fun z => zb (dd z) (x z)) := by
  unfold PM zb
  exact Poly.ite_prop (Poly.nat_eq_comp (mod_c pm_i (lift1 (poly_mC (α := α) hdd hL hLb))) pm_j)
    (pv_app hx pm_z (div_c pm_i (lift1 (poly_mC (α := α) hdd hL hLb)))) (const_c 0)

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_pc2 -/
section

/-! # Corollary 6.16, part 25: openings, keys, `ev` and tables are polynomial-time -/

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS.U6

/-- Polynomial-time families of tables indexed by two extra numbers (e.g. `(μ, ν)`). -/
def PT2 {α : Type} [Coding α] (F : α → ℕ → ℕ → Mat) : Prop := PM (fun y : α × ℕ × ℕ => F y.1 y.2.1 y.2.2)

/-- Polynomial-time families of tables indexed by one extra number (e.g. `r`). -/
def PT1 {α : Type} [Coding α] (F : α → ℕ → Mat) : Prop := PM (fun y : α × ℕ => F y.1 y.2)

/-- Polynomial-time families of tables indexed by `(r, μ, ν)`. -/
def PT3 {α : Type} [Coding α] (F : α → ℕ → ℕ → ℕ → Mat) : Prop :=
  PM (fun y : α × ℕ × ℕ × ℕ => F y.1 y.2.1 y.2.2.1 y.2.2.2)

section
variable {α : Type} [Coding α] {dd : α → ℕ} (hdd : Poly dd) {L : α → List Unit} (hL : Poly L)
  (hLb : ∀ z, (dd z + 2) ^ 8 ≤ (L z).length)
include hdd hL hLb

theorem pv_vsh {x : α → Vec} (hx : PV x) {k : α → ℕ} (hk : Poly k) : PV (fun z => vsh (k z) (x z)) := by
  unfold PV vsh; exact pv_app hx Poly.fst (add_c (Poly.comp hk Poly.fst) Poly.snd)

theorem pm_vbar {V : α → Mat} (hV : PM V) {a : α → ℕ} (ha : Poly a) (ha1 : ∀ z, a z ≤ 1) :
    PM (fun z => vbar (dd z) (V z) (a z)) := by
  have e : (fun z => vbar (dd z) (V z) (a z)) = fun z => fun i j =>
      if a z = 0 then V z i j else hst (len (dd z) 0 * dd z) (mm (dd z) (Hb (dd z) (V z) 0) (V z))
        (mm (dd z) (Hb (dd z) (V z) 1) (V z)) i j := by
    funext z i j; have := ha1 z; interval_cases (a z) <;> simp [vbar]
  rw [e]
  have hlen : Poly (fun z => len (dd z) 0 * dd z) := by
    simp only [len, pow_zero, mul_one]; exact mul_c (poly_L0 (α := α) hdd hL hLb) hdd
  unfold PM
  exact Poly.ite_prop (Poly.nat_eq_comp (lift1 ha) (const_c 0)) hV
    (pm_hst (pm_mm (pm_Hb hdd hL hLb hV (const_c 0)) hV hdd hL (bnd_d hdd hL hLb))
      (pm_mm (pm_Hb hdd hL hLb hV (const_c 1)) hV hdd hL (bnd_d hdd hL hLb)) hlen)

theorem pm_zop {W V : α → Mat} (hW : PM W) (hV : PM V) {x : α → Vec} (hx : PV x) {a : α → ℕ} (ha : Poly a)
    (ha1 : ∀ z, a z ≤ 1) : PM (fun z => zop (dd z) (W z) (V z) (a z) (x z)) := by
  have e : (fun z => zop (dd z) (W z) (V z) (a z) (x z)) = fun z => fun i j =>
      if a z = 0 then zb (dd z) (x z) i j else zop (dd z) (W z) (V z) 1 (x z) i j := by
    funext z i j; have := ha1 z; interval_cases (a z) <;> simp [zop]
  rw [e]
  have hL0 := poly_L0 (α := α) hdd hL hLb
  have hlen0 : Poly (fun z => len (dd z) 0) := by simp only [len, pow_zero, mul_one]; exact hL0
  have hx1 : PV (fun z => vsh (len (dd z) 0) (x z)) := pv_vsh hdd hL hLb hx hlen0
  have hc0 := pm_bcom hdd hL hLb hW hx
  have hc1 := pm_bcom hdd hL hLb hW hx1
  have hu : PV (fun z => vecM (dd z) (hst (dd z) (com (dd z) (W z) 0 (x z)) (com (dd z) (W z) 0 (vsh (len (dd z) 0) (x z))))) :=
    pv_vecM hdd hL hLb (pm_hst hc0 hc1 hdd)
  have hzu := pm_zb hdd hL hLb hu
  have htop : ∀ b : ℕ, PM (fun z => mm (dd z) (mm (mC (dd z)) (zb (dd z) (vecM (dd z) (hst (dd z) (com (dd z) (W z) 0 (x z))
      (com (dd z) (W z) 0 (vsh (len (dd z) 0) (x z)))))) (Jb (dd z) b)) (vbar (dd z) (V z) 0)) := fun b =>
    pm_mm (pm_mm hzu (pm_Jb hdd hL hLb (const_c b)) (poly_mC (α := α) hdd hL hLb) hL (bnd_m hdd hL hLb))
      (pm_vbar hdd hL hLb hV (const_c 0) (fun _ => by omega)) hdd hL (bnd_d hdd hL hLb)
  have hlenD : Poly (fun z => len (dd z) 0 * dd z) := mul_c hlen0 hdd
  have h1 : PM (fun z => zop (dd z) (W z) (V z) 1 (x z)) := by
    simp only [zop]
    exact pm_vst (pm_hst (htop 0) (htop 1) hlenD) (pm_hst (pm_zb hdd hL hLb hx) (pm_zb hdd hL hLb hx1) hlenD)
      (poly_lB (α := α) hdd hL hLb)
  unfold PM
  exact Poly.ite_prop (Poly.nat_eq_comp (lift1 ha) (const_c 0)) (pm_zb hdd hL hLb hx) h1

/-- `ev` of a polynomial-time table at a polynomial-time matrix. -/
theorem pm_ev {F : α → ℕ → ℕ → Mat} (hF : PT2 F) {M : α → Mat} (hM : PM M) :
    PM (fun z => ev (dd z) (F z) (M z)) := by
  unfold ev
  have hd' : Poly (fun y : α × ℕ => dd y.1) := Poly.comp hdd Poly.fst
  have hL' : Poly (fun y : α × ℕ => L y.1) := Poly.comp hL Poly.fst
  have hrep : Poly (fun w : (α × ℕ) × ℕ => (w.1.1, w.1.2, w.2)) :=
    Poly.pair (Poly.comp Poly.fst Poly.fst) (Poly.pair (Poly.comp Poly.snd Poly.fst) Poly.snd)
  have hFr : PM (fun w : (α × ℕ) × ℕ => F w.1.1 w.1.2 w.2) := pm_comp (F := fun y : α × ℕ × ℕ => F y.1 y.2.1 y.2.2) hF hrep
  have hMr : Poly (fun w : (α × ℕ) × ℕ => M w.1.1 w.1.2 w.2) :=
    pm_app hM (Poly.comp Poly.fst Poly.fst) (Poly.comp Poly.snd Poly.fst) Poly.snd
  have hin : PM (fun y : α × ℕ => ∑ ν ∈ range (dd y.1), sm (M y.1 y.2 ν) (F y.1 y.2 ν)) :=
    pm_sum (α := α × ℕ) (F := fun y ν => sm (M y.1 y.2 ν) (F y.1 y.2 ν)) (pm_sm hFr hMr) hd' hL'
      (fun y => bnd_d hdd hL hLb y.1)
  exact pm_sum (F := fun z μ => ∑ ν ∈ range (dd z), sm (M z μ ν) (F z μ ν)) hin hdd hL (bnd_d hdd hL hLb)

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_pt -/
section

/-! # Corollary 6.16, part 26: base layer-proof tables are polynomial-time -/

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS.U6

/-- The size data of a context: `d`, the witness, and the bound. -/
structure SzOK {α : Type} [Coding α] (dd : α → ℕ) (L : α → List Unit) : Prop where
  hd : Poly dd
  hL : Poly L
  hb : ∀ z, (dd z + 2) ^ 8 ≤ (L z).length

theorem SzOK.lift {α β : Type} [Coding α] [Coding β] {dd : α → ℕ} {L : α → List Unit} (h : SzOK dd L)
    {g : β → α} (hg : Poly g) : SzOK (fun y => dd (g y)) (fun y => L (g y)) :=
  ⟨Poly.comp h.hd hg, Poly.comp h.hL hg, fun y => h.hb (g y)⟩

section
variable {α : Type} [Coding α]

theorem pv_unit {o : α → ℕ} (ho : Poly o) : PV (fun z => unit (o z)) := by
  unfold PV unit; exact Poly.ite_prop (Poly.nat_eq_comp Poly.snd (Poly.comp ho Poly.fst)) (const_c 1) (const_c 0)

/-- The output weights `w_{o,r}`. -/
theorem poly_wt {dd : α → ℕ} {L : α → List Unit} (hS : SzOK dd L) {W : α → Mat} (hW : PM W)
    {o r : α → ℕ} (ho : Poly o) (hr : Poly r) : Poly (fun z => wt (dd z) (W z) (o z) (r z)) := by
  unfold wt
  have h1 := pv_vecM hS.hd hS.hL hS.hb (pm_bcom hS.hd hS.hL hS.hb hW (pv_unit ho))
  exact pv_app h1 Poly.identity hr

theorem poly_tau {ts : α → List Term} (hts : Poly ts) {k : α → ℕ} (hk : Poly k) :
    Poly (fun z => tauOf (ts z) (k z)) := by
  unfold tauOf
  have : (fun z => (ts z).getD (k z) (0, 0, 0, 0)) = fun z => (ts z)[k z]?.getD (0, 0, 0, 0) := by
    funext z; rw [List.getD_eq_getElem?_getD]
  rw [this]; exact Poly.list_getD_comp _ hts hk

end

section
variable {α : Type} [Coding α]

/-- Projections out of the table context `γ × ℕ`, `γ = α × ℕ × ℕ × ℕ` (`(z, r, μ, ν), k`). -/
theorem pk_z : Poly (fun w : (α × ℕ × ℕ × ℕ) × ℕ => w.1.1) := Poly.comp Poly.fst Poly.fst
theorem pk_r : Poly (fun w : (α × ℕ × ℕ × ℕ) × ℕ => w.1.2.1) := Poly.comp Poly.fst (Poly.comp Poly.snd Poly.fst)
theorem pk_μ : Poly (fun w : (α × ℕ × ℕ × ℕ) × ℕ => w.1.2.2.1) :=
  Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst))
theorem pk_ν : Poly (fun w : (α × ℕ × ℕ × ℕ) × ℕ => w.1.2.2.2) :=
  Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst))

theorem witK {ts : α → List Term} (hts : Poly ts) : Poly (fun y : α × ℕ × ℕ × ℕ => (ts y.1).map (fun _ => ())) :=
  Poly.list_map (f := fun (_ : α × ℕ × ℕ × ℕ) (_ : Term) => ()) (const_c ()) (Poly.comp hts Poly.fst)

theorem pr_z : Poly (fun w : (α × ℕ) × ℕ => w.1.1) := Poly.comp Poly.fst Poly.fst
theorem pr_r : Poly (fun w : (α × ℕ) × ℕ => w.1.2) := Poly.comp Poly.snd Poly.fst
theorem witK1 {ts : α → List Term} (hts : Poly ts) : Poly (fun y : α × ℕ => (ts y.1).map (fun _ => ())) :=
  Poly.list_map (f := fun (_ : α × ℕ) (_ : Term) => ()) (const_c ()) (Poly.comp hts Poly.fst)

end

section
variable {α : Type} [Coding α] {dd : α → ℕ} {L : α → List Unit} (hS : SzOK dd L)
  {W V : α → Mat} (hW : PM W) (hV : PM V) {a : α → ℕ} (ha : Poly a) (ha1 : ∀ z, a z ≤ 1)
  {ts : α → List Term} (hts : Poly ts)
include hS hW hV ha ha1 hts

/-- The base digest table. -/
theorem pt_baseQ : PT3 (fun z => baseQ (dd z) (W z) (V z) (a z) (tauOf (ts z)) (ts z).length) := by
  unfold PT3 baseQ
  have hS' := hS.lift (pk_z (α := α))
  have hW' : PM (fun w : (α × ℕ × ℕ × ℕ) × ℕ => W w.1.1) := pm_comp hW pk_z
  have hV' : PM (fun w : (α × ℕ × ℕ × ℕ) × ℕ => V w.1.1) := pm_comp hV pk_z
  have hτ : Poly (fun w : (α × ℕ × ℕ × ℕ) × ℕ => tauOf (ts w.1.1) w.2) := poly_tau (Poly.comp hts pk_z) Poly.snd
  have hvb := pm_vbar hS'.hd hS'.hL hS'.hb hV' (Poly.comp ha pk_z) (fun w => ha1 w.1.1)
  have hcoef : Poly (fun w : (α × ℕ × ℕ × ℕ) × ℕ =>
      (tauOf (ts w.1.1) w.2).2.2.2 * wt (dd w.1.1) (W w.1.1) (tauOf (ts w.1.1) w.2).2.2.1 w.1.2.1) :=
    imul_c (Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd hτ)))
      (poly_wt hS' hW' (Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.snd hτ))) pk_r)
  have hmat := pm_mm (pm_mm (pm_cb hS'.hd hS'.hL hS'.hb hvb (Poly.comp Poly.fst hτ)) (pm_E hS'.hd hS'.hL hS'.hb (pk_μ (α := α)) (pk_ν (α := α)))
      hS'.hd hS'.hL (bnd_d hS'.hd hS'.hL hS'.hb))
    (pm_cb hS'.hd hS'.hL hS'.hb hvb (Poly.comp Poly.fst (Poly.comp Poly.snd hτ))) hS'.hd hS'.hL (bnd_d hS'.hd hS'.hL hS'.hb)
  exact pm_sum (α := α × ℕ × ℕ × ℕ)
    (F := fun y k => sm ((tauOf (ts y.1) k).2.2.2 * wt (dd y.1) (W y.1) (tauOf (ts y.1) k).2.2.1 y.2.1)
      (mm (dd y.1) (mm (dd y.1) (cb (dd y.1) (vbar (dd y.1) (V y.1) (a y.1)) (tauOf (ts y.1) k).1) (E y.2.2.1 y.2.2.2))
        (cb (dd y.1) (vbar (dd y.1) (V y.1) (a y.1)) (tauOf (ts y.1) k).2.1)))
    (pm_sm hmat hcoef) (len_c (Poly.comp hts Poly.fst)) (witK hts) (fun y => by simp)

variable {x : α → Vec} (hx : PV x)
include hx

theorem pt_baseT : PT3 (fun z => baseT (dd z) (W z) (V z) (a z) (tauOf (ts z)) (ts z).length (x z)) := by
  unfold PT3 baseT
  have hS' := hS.lift (pk_z (α := α))
  have hW' : PM (fun w : (α × ℕ × ℕ × ℕ) × ℕ => W w.1.1) := pm_comp hW pk_z
  have hV' : PM (fun w : (α × ℕ × ℕ × ℕ) × ℕ => V w.1.1) := pm_comp hV pk_z
  have hx' : PV (fun w : (α × ℕ × ℕ × ℕ) × ℕ => x w.1.1) := pv_app hx (Poly.comp pk_z Poly.fst) Poly.snd
  have hτ : Poly (fun w : (α × ℕ × ℕ × ℕ) × ℕ => tauOf (ts w.1.1) w.2) := poly_tau (Poly.comp hts pk_z) Poly.snd
  have hvb := pm_vbar hS'.hd hS'.hL hS'.hb hV' (Poly.comp ha pk_z) (fun w => ha1 w.1.1)
  have hzp := pm_zop hS'.hd hS'.hL hS'.hb hW' hV' hx' (Poly.comp ha pk_z) (fun w => ha1 w.1.1)
  have hcoef : Poly (fun w : (α × ℕ × ℕ × ℕ) × ℕ =>
      (tauOf (ts w.1.1) w.2).2.2.2 * wt (dd w.1.1) (W w.1.1) (tauOf (ts w.1.1) w.2).2.2.1 w.1.2.1) :=
    imul_c (Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd hτ)))
      (poly_wt hS' hW' (Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.snd hτ))) pk_r)
  have hmat := pm_mm (pm_mm (pm_cb hS'.hd hS'.hL hS'.hb hzp (Poly.comp Poly.fst hτ))
      (pm_E hS'.hd hS'.hL hS'.hb (pk_μ (α := α)) (pk_ν (α := α))) hS'.hd hS'.hL (bnd_d hS'.hd hS'.hL hS'.hb))
    (pm_cb hS'.hd hS'.hL hS'.hb hvb (Poly.comp Poly.fst (Poly.comp Poly.snd hτ))) hS'.hd hS'.hL (bnd_d hS'.hd hS'.hL hS'.hb)
  exact pm_sum (α := α × ℕ × ℕ × ℕ)
    (F := fun y k => sm ((tauOf (ts y.1) k).2.2.2 * wt (dd y.1) (W y.1) (tauOf (ts y.1) k).2.2.1 y.2.1)
      (mm (dd y.1) (mm (dd y.1) (cb (dd y.1) (zop (dd y.1) (W y.1) (V y.1) (a y.1) (x y.1)) (tauOf (ts y.1) k).1) (E y.2.2.1 y.2.2.2))
        (cb (dd y.1) (vbar (dd y.1) (V y.1) (a y.1)) (tauOf (ts y.1) k).2.1)))
    (pm_sm hmat hcoef) (len_c (Poly.comp hts Poly.fst)) (witK hts) (fun y => by simp)

theorem pt_baseRL :
    PT1 (fun z => baseR (dd z) (W z) (V z) (a z) (tauOf (ts z)) (ts z).length (x z)) ∧
    PT1 (fun z => baseL (dd z) (W z) (V z) (a z) (tauOf (ts z)) (ts z).length (x z)) := by
  unfold PT1 baseR baseL
  have hS' := hS.lift (pr_z (α := α))
  have hW' : PM (fun w : (α × ℕ) × ℕ => W w.1.1) := pm_comp hW pr_z
  have hV' : PM (fun w : (α × ℕ) × ℕ => V w.1.1) := pm_comp hV pr_z
  have hx' : PV (fun w : (α × ℕ) × ℕ => x w.1.1) := pv_app hx (Poly.comp pr_z Poly.fst) Poly.snd
  have hτ : Poly (fun w : (α × ℕ) × ℕ => tauOf (ts w.1.1) w.2) := poly_tau (Poly.comp hts pr_z) Poly.snd
  have hvb := pm_vbar hS'.hd hS'.hL hS'.hb hV' (Poly.comp ha pr_z) (fun w => ha1 w.1.1)
  have hzp := pm_zop hS'.hd hS'.hL hS'.hb hW' hV' hx' (Poly.comp ha pr_z) (fun w => ha1 w.1.1)
  have hcoef : Poly (fun w : (α × ℕ) × ℕ =>
      (tauOf (ts w.1.1) w.2).2.2.2 * wt (dd w.1.1) (W w.1.1) (tauOf (ts w.1.1) w.2).2.2.1 w.1.2 * x w.1.1 (tauOf (ts w.1.1) w.2).1) :=
    imul_c (imul_c (Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd hτ)))
      (poly_wt hS' hW' (Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.snd hτ))) pr_r))
      (pv_app hx pr_z (Poly.comp Poly.fst hτ))
  constructor
  · exact pm_sum (α := α × ℕ)
      (F := fun y k => sm ((tauOf (ts y.1) k).2.2.2 * wt (dd y.1) (W y.1) (tauOf (ts y.1) k).2.2.1 y.2 * x y.1 (tauOf (ts y.1) k).1)
        (cb (dd y.1) (vbar (dd y.1) (V y.1) (a y.1)) (tauOf (ts y.1) k).2.1))
      (pm_sm (pm_cb hS'.hd hS'.hL hS'.hb hvb (Poly.comp Poly.fst (Poly.comp Poly.snd hτ))) hcoef)
      (len_c (Poly.comp hts Poly.fst)) (witK1 hts) (fun y => by simp)
  · exact pm_sum (α := α × ℕ)
      (F := fun y k => sm ((tauOf (ts y.1) k).2.2.2 * wt (dd y.1) (W y.1) (tauOf (ts y.1) k).2.2.1 y.2 * x y.1 (tauOf (ts y.1) k).1)
        (cb (dd y.1) (zop (dd y.1) (W y.1) (V y.1) (a y.1) (x y.1)) (tauOf (ts y.1) k).2.1))
      (pm_sm (pm_cb hS'.hd hS'.hL hS'.hb hzp (Poly.comp Poly.fst (Poly.comp Poly.snd hτ))) hcoef)
      (len_c (Poly.comp hts Poly.fst)) (witK1 hts) (fun y => by simp)

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_pt2 -/
section

/-! # Corollary 6.16, part 27: merges and derived quantities are polynomial-time -/

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS.U6

/-- Projection of the merge context `((z, r, μ, ν), b), r'`. -/
theorem mq_y {α : Type} [Coding α] : Poly (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => w.1.1) := Poly.comp Poly.fst Poly.fst

theorem ml_y {α : Type} [Coding α] : Poly (fun w : ((α × ℕ) × ℕ) × ℕ => w.1.1) := Poly.comp Poly.fst Poly.fst

theorem two_le_wit {α : Type} [Coding α] {dd : α → ℕ} {L : α → List Unit} (hS : SzOK dd L) (z : α) :
    2 ≤ (L z).length :=
  calc 2 ≤ 2 ^ 8 := by norm_num
    _ ≤ (dd z + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    _ ≤ _ := hS.hb z

section
variable {α : Type} [Coding α] {dd : α → ℕ} {L : α → List Unit} (hS : SzOK dd L) {W V : α → Mat} (hW : PM W) (hV : PM V)
include hS hW hV

theorem poly_Nc {b r r' : α → ℕ} (hb : Poly b) (hr : Poly r) (hr' : Poly r') :
    Poly (fun z => Nc (dd z) (W z) (b z) (r z) (r' z)) := by
  unfold Nc
  exact pm_app hW Poly.identity (mod_c hr hS.hd)
    (add_c (mul_c (add_c (mul_c hb (mul_c hS.hd hS.hd)) hr') hS.hd) (div_c hr hS.hd))

theorem pt_dmergeQ {Q : α → ℕ → ℕ → ℕ → Mat} (hQ : PT3 Q) : PT3 (fun z => dmergeQ (dd z) (W z) (V z) (Q z)) := by
  unfold PT3 dmergeQ
  -- context `w = ((y, b), r')` with `y = (z, r, μ, ν)`
  have hz : Poly (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => w.1.1.1) := Poly.comp Poly.fst mq_y
  have hS' := hS.lift hz
  have hW' : PM (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => W w.1.1.1) := pm_comp hW hz
  have hV' : PM (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => V w.1.1.1) := pm_comp hV hz
  have hb : Poly (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => w.1.2) := Poly.comp Poly.snd Poly.fst
  have hr : Poly (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => w.1.1.2.1) := Poly.comp Poly.fst (Poly.comp Poly.snd mq_y)
  have hμ : Poly (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => w.1.1.2.2.1) :=
    Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.snd mq_y))
  have hν : Poly (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => w.1.1.2.2.2) :=
    Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd mq_y))
  have hHb := pm_Hb hS'.hd hS'.hL hS'.hb hV' hb
  have hM := pm_mm (pm_E hS'.hd hS'.hL hS'.hb hμ hν) hHb hS'.hd hS'.hL (bnd_d hS'.hd hS'.hL hS'.hb)
  have hQr : PT2 (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => Q w.1.1.1 w.2) := by
    unfold PT2
    exact pm_comp (F := fun y : α × ℕ × ℕ × ℕ => Q y.1 y.2.1 y.2.2.1 y.2.2.2) hQ
      (Poly.pair (Poly.comp hz Poly.fst) (Poly.pair (Poly.comp Poly.snd Poly.fst) (Poly.pair (Poly.comp Poly.fst Poly.snd)
        (Poly.comp Poly.snd Poly.snd))))
  have hterm := pm_sm (pm_mm hHb (pm_ev hS'.hd hS'.hL hS'.hb hQr hM) hS'.hd hS'.hL (bnd_d hS'.hd hS'.hL hS'.hb))
    (poly_Nc hS' hW' hV' hb hr Poly.snd)
  -- inner sum over `r' < d²`, outer over `b < 2`
  have hSb := hS.lift (Poly.comp Poly.fst Poly.fst : Poly (fun w : (α × ℕ × ℕ × ℕ) × ℕ => w.1.1))
  have hinner := pm_sum (α := (α × ℕ × ℕ × ℕ) × ℕ)
    (F := fun yb r' => sm (Nc (dd yb.1.1) (W yb.1.1) yb.2 yb.1.2.1 r')
      (mm (dd yb.1.1) (Hb (dd yb.1.1) (V yb.1.1) yb.2) (ev (dd yb.1.1) (Q yb.1.1 r')
        (mm (dd yb.1.1) (E yb.1.2.2.1 yb.1.2.2.2) (Hb (dd yb.1.1) (V yb.1.1) yb.2)))))
    hterm (mul_c hSb.hd hSb.hd) hSb.hL (fun yb => by
      have := bnd_m hSb.hd hSb.hL hSb.hb yb; simp only [mC, L0] at this; nlinarith [Nat.zero_le (dd yb.1.1)])
  exact pm_sum (α := α × ℕ × ℕ × ℕ)
    (F := fun y b => ∑ r' ∈ range (dd y.1 * dd y.1), sm (Nc (dd y.1) (W y.1) b y.2.1 r')
      (mm (dd y.1) (Hb (dd y.1) (V y.1) b) (ev (dd y.1) (Q y.1 r') (mm (dd y.1) (E y.2.2.1 y.2.2.2) (Hb (dd y.1) (V y.1) b)))))
    hinner (const_c 2) (Poly.comp hS.hL Poly.fst) (fun y => two_le_wit hS y.1)

theorem pt_mergeT {Q T0 T1 : α → ℕ → ℕ → ℕ → Mat} (hQ : PT3 Q) (h0 : PT3 T0) (h1 : PT3 T1) {C0 C1 : α → Mat}
    (hC0 : PM C0) (hC1 : PM C1) : PT3 (fun z => mergeT (dd z) (W z) (V z) (C0 z) (C1 z) (Q z) (T0 z) (T1 z)) := by
  unfold PT3 mergeT
  have hz : Poly (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => w.1.1.1) := Poly.comp Poly.fst mq_y
  have hS' := hS.lift hz
  have hW' : PM (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => W w.1.1.1) := pm_comp hW hz
  have hV' : PM (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => V w.1.1.1) := pm_comp hV hz
  have hb : Poly (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => w.1.2) := Poly.comp Poly.snd Poly.fst
  have hr : Poly (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => w.1.1.2.1) := Poly.comp Poly.fst (Poly.comp Poly.snd mq_y)
  have hμ : Poly (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => w.1.1.2.2.1) :=
    Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.snd mq_y))
  have hν : Poly (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => w.1.1.2.2.2) :=
    Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd mq_y))
  have hHb := pm_Hb hS'.hd hS'.hL hS'.hb hV' hb
  have hM := pm_mm (pm_E hS'.hd hS'.hL hS'.hb hμ hν) hHb hS'.hd hS'.hL (bnd_d hS'.hd hS'.hL hS'.hb)
  have hrep : ∀ {F : α → ℕ → ℕ → ℕ → Mat}, PT3 F → PT2 (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => F w.1.1.1 w.2) := by
    intro F hF
    unfold PT2
    exact pm_comp (F := fun y : α × ℕ × ℕ × ℕ => F y.1 y.2.1 y.2.2.1 y.2.2.2) hF
      (Poly.pair (Poly.comp hz Poly.fst) (Poly.pair (Poly.comp Poly.snd Poly.fst) (Poly.pair (Poly.comp Poly.fst Poly.snd)
        (Poly.comp Poly.snd Poly.snd))))
  have hT : PT2 (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => (if w.1.2 = 0 then T0 else T1) w.1.1.1 w.2) := by
    unfold PT2 PM
    have := Poly.ite_prop (Poly.nat_eq_comp (Poly.comp hb (Poly.comp Poly.fst Poly.fst)) (const_c 0)) (hrep h0) (hrep h1)
    refine (congrArg Automatic.Poly (funext fun x => ?_)).mp this
    simp only []; split_ifs <;> rfl
  have hu : PV (fun w : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => vecM (dd w.1.1.1) (hst (dd w.1.1.1) (C0 w.1.1.1) (C1 w.1.1.1))) :=
    pv_vecM hS'.hd hS'.hL hS'.hb (pm_hst (pm_comp hC0 hz) (pm_comp hC1 hz) hS'.hd)
  have htop := pm_mm (pm_mm (pm_zb hS'.hd hS'.hL hS'.hb hu) (pm_Jb hS'.hd hS'.hL hS'.hb hb) (poly_mC (α := _) hS'.hd hS'.hL hS'.hb)
      hS'.hL (bnd_m hS'.hd hS'.hL hS'.hb))
    (pm_ev hS'.hd hS'.hL hS'.hb (hrep hQ) hM) hS'.hd hS'.hL (bnd_d hS'.hd hS'.hL hS'.hb)
  have hterm := pm_sm (pm_vst htop (pm_ev hS'.hd hS'.hL hS'.hb hT hM) (poly_lB (α := _) hS'.hd hS'.hL hS'.hb))
    (poly_Nc hS' hW' hV' hb hr Poly.snd)
  have hSb := hS.lift (Poly.comp Poly.fst Poly.fst : Poly (fun w : (α × ℕ × ℕ × ℕ) × ℕ => w.1.1))
  have hinner := pm_sum (α := (α × ℕ × ℕ × ℕ) × ℕ) (F := fun yb r' => sm (Nc (dd yb.1.1) (W yb.1.1) yb.2 yb.1.2.1 r')
      (vst (lB (dd yb.1.1)) (mm (dd yb.1.1) (mm (mC (dd yb.1.1)) (zb (dd yb.1.1) (vecM (dd yb.1.1) (hst (dd yb.1.1) (C0 yb.1.1) (C1 yb.1.1))))
        (Jb (dd yb.1.1) yb.2)) (ev (dd yb.1.1) (Q yb.1.1 r') (mm (dd yb.1.1) (E yb.1.2.2.1 yb.1.2.2.2) (Hb (dd yb.1.1) (V yb.1.1) yb.2))))
        (ev (dd yb.1.1) ((if yb.2 = 0 then T0 else T1) yb.1.1 r') (mm (dd yb.1.1) (E yb.1.2.2.1 yb.1.2.2.2) (Hb (dd yb.1.1) (V yb.1.1) yb.2)))))
    hterm (mul_c hSb.hd hSb.hd) hSb.hL (fun yb => by
      have := bnd_m hSb.hd hSb.hL hSb.hb yb; simp only [mC, L0] at this; nlinarith [Nat.zero_le (dd yb.1.1)])
  exact pm_sum (α := α × ℕ × ℕ × ℕ) (F := fun y b => ∑ r' ∈ range (dd y.1 * dd y.1), sm (Nc (dd y.1) (W y.1) b y.2.1 r')
      (vst (lB (dd y.1)) (mm (dd y.1) (mm (mC (dd y.1)) (zb (dd y.1) (vecM (dd y.1) (hst (dd y.1) (C0 y.1) (C1 y.1)))) (Jb (dd y.1) b))
        (ev (dd y.1) (Q y.1 r') (mm (dd y.1) (E y.2.2.1 y.2.2.2) (Hb (dd y.1) (V y.1) b))))
        (ev (dd y.1) ((if b = 0 then T0 else T1) y.1 r') (mm (dd y.1) (E y.2.2.1 y.2.2.2) (Hb (dd y.1) (V y.1) b)))))
    hinner (const_c 2) (Poly.comp hS.hL Poly.fst) (fun y => two_le_wit hS y.1)

theorem pt_mergeL {R0 R1 L0' L1' : α → ℕ → Mat} (hR0 : PT1 R0) (hR1 : PT1 R1) (hL0 : PT1 L0') (hL1 : PT1 L1')
    {C0 C1 : α → Mat} (hC0 : PM C0) (hC1 : PM C1) :
    PT1 (fun z => mergeL (dd z) (W z) (V z) (C0 z) (C1 z) (R0 z) (R1 z) (L0' z) (L1' z)) := by
  unfold PT1 mergeL
  have hz : Poly (fun w : ((α × ℕ) × ℕ) × ℕ => w.1.1.1) := Poly.comp Poly.fst ml_y
  have hS' := hS.lift hz
  have hW' : PM (fun w : ((α × ℕ) × ℕ) × ℕ => W w.1.1.1) := pm_comp hW hz
  have hV' : PM (fun w : ((α × ℕ) × ℕ) × ℕ => V w.1.1.1) := pm_comp hV hz
  have hb : Poly (fun w : ((α × ℕ) × ℕ) × ℕ => w.1.2) := Poly.comp Poly.snd Poly.fst
  have hr : Poly (fun w : ((α × ℕ) × ℕ) × ℕ => w.1.1.2) := Poly.comp Poly.snd ml_y
  have hrep : ∀ {F : α → ℕ → Mat}, PT1 F → PM (fun w : ((α × ℕ) × ℕ) × ℕ => F w.1.1.1 w.2) := by
    intro F hF; unfold PT1 at hF
    exact pm_comp (F := fun y : α × ℕ => F y.1 y.2) hF (Poly.pair hz Poly.snd)
  have hsel : ∀ {F0 F1 : α → ℕ → Mat}, PT1 F0 → PT1 F1 →
      PM (fun w : ((α × ℕ) × ℕ) × ℕ => (if w.1.2 = 0 then F0 else F1) w.1.1.1 w.2) := by
    intro F0 F1 h0 h1
    unfold PM
    have := Poly.ite_prop (Poly.nat_eq_comp (Poly.comp hb Poly.fst) (const_c 0)) (hrep h0) (hrep h1)
    refine (congrArg Automatic.Poly (funext fun x => ?_)).mp this
    simp only []; split_ifs <;> rfl
  have hu : PV (fun w : ((α × ℕ) × ℕ) × ℕ => vecM (dd w.1.1.1) (hst (dd w.1.1.1) (C0 w.1.1.1) (C1 w.1.1.1))) :=
    pv_vecM hS'.hd hS'.hL hS'.hb (pm_hst (pm_comp hC0 hz) (pm_comp hC1 hz) hS'.hd)
  have htop := pm_mm (pm_mm (pm_zb hS'.hd hS'.hL hS'.hb hu) (pm_Jb hS'.hd hS'.hL hS'.hb hb) (poly_mC (α := _) hS'.hd hS'.hL hS'.hb)
      hS'.hL (bnd_m hS'.hd hS'.hL hS'.hb)) (hsel hR0 hR1) hS'.hd hS'.hL (bnd_d hS'.hd hS'.hL hS'.hb)
  have hterm := pm_sm (pm_vst htop (hsel hL0 hL1) (poly_lB (α := _) hS'.hd hS'.hL hS'.hb)) (poly_Nc hS' hW' hV' hb hr Poly.snd)
  have hSb := hS.lift (Poly.comp Poly.fst Poly.fst : Poly (fun w : (α × ℕ) × ℕ => w.1.1))
  have hinner := pm_sum (α := (α × ℕ) × ℕ) (F := fun yb r' => sm (Nc (dd yb.1.1) (W yb.1.1) yb.2 yb.1.2 r')
      (vst (lB (dd yb.1.1)) (mm (dd yb.1.1) (mm (mC (dd yb.1.1)) (zb (dd yb.1.1) (vecM (dd yb.1.1) (hst (dd yb.1.1) (C0 yb.1.1) (C1 yb.1.1))))
        (Jb (dd yb.1.1) yb.2)) ((if yb.2 = 0 then R0 else R1) yb.1.1 r')) ((if yb.2 = 0 then L0' else L1') yb.1.1 r')))
    hterm (mul_c hSb.hd hSb.hd) hSb.hL (fun yb => by
      have := bnd_m hSb.hd hSb.hL hSb.hb yb; simp only [mC, L0] at this; nlinarith [Nat.zero_le (dd yb.1.1)])
  exact pm_sum (α := α × ℕ) (F := fun y b => ∑ r' ∈ range (dd y.1 * dd y.1), sm (Nc (dd y.1) (W y.1) b y.2 r')
      (vst (lB (dd y.1)) (mm (dd y.1) (mm (mC (dd y.1)) (zb (dd y.1) (vecM (dd y.1) (hst (dd y.1) (C0 y.1) (C1 y.1)))) (Jb (dd y.1) b))
        ((if b = 0 then R0 else R1) y.1 r')) ((if b = 0 then L0' else L1') y.1 r')))
    hinner (const_c 2) (Poly.comp hS.hL Poly.fst) (fun y => two_le_wit hS y.1)

/-- The derived `R` table. -/
theorem pt_derR {T : α → ℕ → ℕ → ℕ → Mat} (hT : PT3 T) {g : α → ℕ} (hg : Poly g) (hgd : ∀ z, g z ≤ dd z)
    (hpos : ∀ z, 0 < dd z) (hsup : ∀ z, Sup (dd z) (mC (dd z)) (W z)) :
    PT1 (fun z => derR (dd z) (W z) (V z) (g z) (T z)) := by
  unfold PT1 derR PM
  have hz : Poly (fun w : (α × ℕ) × ℕ × ℕ => w.1.1) := Poly.comp Poly.fst Poly.fst
  have hS' := hS.lift (Poly.fst : Poly (fun y : α × ℕ => y.1))
  have hsum : PM (fun y : α × ℕ => ∑ μ ∈ range (dd y.1), T y.1 y.2 μ μ) := by
    refine pm_sum (α := α × ℕ) (F := fun y μ => T y.1 y.2 μ μ) ?_ hS'.hd hS'.hL (fun y => bnd_d hS'.hd hS'.hL hS'.hb y)
    unfold PT3 at hT
    exact pm_comp (F := fun y : α × ℕ × ℕ × ℕ => T y.1 y.2.1 y.2.2.1 y.2.2.2) hT
      (Poly.pair (Poly.comp Poly.fst Poly.fst) (Poly.pair (Poly.comp Poly.snd Poly.fst) (Poly.pair Poly.snd Poly.snd)))
  have hbgm := pm_mm (pm_bg hS'.hd hS'.hL hS'.hb (pm_comp hW Poly.fst) (pm_comp hV Poly.fst) (Poly.comp hg Poly.fst)
      (fun y => hpos y.1) (fun y => hsup y.1)) hsum (mul_c (add_c (Poly.comp hg Poly.fst) (const_c 1))
        (poly_lB (α := _) hS'.hd hS'.hL hS'.hb)) hS'.hL (fun y => by
      have h1 := hS'.hb y
      have h2 := hgd y.1
      simp only [lB, mC, L0]
      calc (g y.1 + 1) * (2 * dd y.1 * dd y.1 * (2 * dd y.1 * dd y.1 * dd y.1))
          ≤ (dd y.1 + 2) * ((dd y.1 + 2) * (dd y.1 + 2) * (dd y.1 + 2) * ((dd y.1 + 2) * (dd y.1 + 2) * (dd y.1 + 2) * (dd y.1 + 2))) := by
            gcongr <;> omega
        _ = (dd y.1 + 2) ^ 8 := by ring
        _ ≤ _ := h1)
  exact Poly.ite_prop (and_c (Poly.nat_lt_comp pm_i (lift1 hS'.hd)) (Poly.nat_lt_comp pm_j (lift1 hS'.hd)))
    (ineg_c (pm_app hbgm pm_z (add_c (mul_c (add_c (Poly.comp (f := g) (g := fun w : (α × ℕ) × ℕ × ℕ => w.1.1) hg hz) (const_c 1)) (lift1 hS'.hd)) pm_i) pm_j))
    (const_c 0)

theorem poly_derY {Lt : α → ℕ → Mat} (hLt : PT1 Lt) {g : α → ℕ} (hg : Poly g) (hgd : ∀ z, g z ≤ dd z)
    (hpos : ∀ z, 0 < dd z) (hsup : ∀ z, Sup (dd z) (mC (dd z)) (W z)) :
    Poly (fun y : α × ℕ => derY (dd y.1) (W y.1) (V y.1) (g y.1) (Lt y.1) y.2) := by
  unfold derY
  have hS' := hS.lift (Poly.fst : Poly (fun y : α × ℕ => y.1))
  have hbgm := pm_mm (pm_bg hS'.hd hS'.hL hS'.hb (pm_comp hW Poly.fst) (pm_comp hV Poly.fst) (Poly.comp hg Poly.fst)
      (fun y => hpos y.1) (fun y => hsup y.1)) (by unfold PT1 at hLt; exact hLt)
      (mul_c (add_c (Poly.comp hg Poly.fst) (const_c 1)) (poly_lB (α := _) hS'.hd hS'.hL hS'.hb)) hS'.hL (fun y => by
      have h1 := hS'.hb y
      have h2 := hgd y.1
      simp only [lB, mC, L0]
      calc (g y.1 + 1) * (2 * dd y.1 * dd y.1 * (2 * dd y.1 * dd y.1 * dd y.1))
          ≤ (dd y.1 + 2) * ((dd y.1 + 2) * (dd y.1 + 2) * (dd y.1 + 2) * ((dd y.1 + 2) * (dd y.1 + 2) * (dd y.1 + 2) * (dd y.1 + 2))) := by
            gcongr <;> omega
        _ = (dd y.1 + 2) ^ 8 := by ring
        _ ≤ _ := h1)
  exact ineg_c (pm_app hbgm Poly.identity (mul_c (add_c (Poly.comp hg Poly.fst) (const_c 1)) hS'.hd) (const_c 0))

end

section
variable {α : Type} [Coding α]

theorem pm_unvec {dd : α → ℕ} (hdd : Poly dd) {y : α × ℕ → ℤ} (hy : Poly y) :
    PM (fun z => unvec (dd z) (fun r => y (z, r))) := by
  unfold PM unvec
  exact Poly.ite_prop (and_c (Poly.nat_lt_comp pm_i (lift1 hdd)) (Poly.nat_lt_comp pm_j (lift1 hdd)))
    (Poly.comp hy (Poly.pair pm_z (add_c (mul_c pm_j (lift1 hdd)) pm_i))) (const_c 0)

/-- **Bounded universal checks are polynomial-time.** -/
theorem all_range_c [Inhabited α] {p : α × ℕ → Bool} (hp : Poly p) {n : α → ℕ} (hn : Poly n) {L : α → List Unit} (hL : Poly L)
    (hb : ∀ z, n z ≤ (L z).length) : Poly (fun z => (List.range (n z)).all (fun i => p (z, i))) := by
  have e : (fun z => (List.range (n z)).all (fun i => p (z, i))) =
      fun z => ((List.range (n z)).filter (fun i => !p (z, i))).isEmpty := by
    funext z
    rw [Bool.eq_iff_iff, List.all_eq_true, List.isEmpty_iff, List.filter_eq_nil_iff]
    simp
  rw [e]
  exact Poly.comp Poly.list_empty (Poly.list_filter (Poly.comp Poly.bool_not hp) (range_bd_c hn hL hb))

theorem all_range_iff (n : ℕ) (p : ℕ → Bool) : (List.range n).all p = true ↔ ∀ i < n, p i = true := by
  simp [List.all_eq_true]

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_acc -/
section

/-! # Corollary 6.16, part 28: the acceptance test as a Boolean -/

namespace PPADSIS.SubexpSIS.U6

open Finset

theorem flat2 (A B : ℕ) (P : ℕ → ℕ → Prop) : (∀ k < A * B, P (k / B) (k % B)) ↔ (∀ a < A, ∀ b < B, P a b) := by
  constructor
  · intro h a ha b hb
    have hk : a * B + b < A * B := by
      calc a * B + b < a * B + B := by omega
        _ = (a + 1) * B := by ring
        _ ≤ A * B := Nat.mul_le_mul_right _ ha
    have := h _ hk
    rwa [idx_div hb, idx_mod hb] at this
  · intro h k hk
    have hB : 0 < B := by rcases Nat.eq_zero_or_pos B with h0 | h0 <;> simp_all
    exact h _ (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) _ (Nat.mod_lt _ hB)

section
variable (d : ℕ)

/-- The left and right sides of the `T`-identities at the flat index. -/
def accTL (W V : Mat) (g : ℕ) (T : ℕ → ℕ → ℕ → Mat) (r μ ν i j : ℕ) : ℤ :=
  mm ((g + 1) * lB d) (bg d W V g) (T r μ ν) i j

def accTR (W V : Mat) (g : ℕ) (C : Mat) (Q T : ℕ → ℕ → ℕ → Mat) (r μ ν i j : ℕ) : ℤ :=
  vst d (mm d C (Q r μ ν)) (vst (g * d) 0 (-(mm d (E μ ν) (derR d W V g T r)))) i j

def accLL (W V : Mat) (g : ℕ) (L : ℕ → Mat) (r i j : ℕ) : ℤ := mm ((g + 1) * lB d) (bg d W V g) (L r) i j

def accLR (W V : Mat) (g : ℕ) (C : Mat) (T : ℕ → ℕ → ℕ → Mat) (L : ℕ → Mat) (r i j : ℕ) : ℤ :=
  vst d (mm d C (derR d W V g T r)) (vst (g * d) 0 (-(sm (derY d W V g L r) (idm d)))) i j

/-- **The acceptance test** (checks 2–4 of `PVer`) over flattened index ranges. -/
def accB (W V : Mat) (g : ℕ) (C : Mat) (Q T : ℕ → ℕ → ℕ → Mat) (L : ℕ → Mat) : Bool :=
  (List.range (d * d * d * d * ((g + 2) * d) * d)).all (fun k =>
    decide (accTL d W V g T (k / d / ((g + 2) * d) / d / d) (k / d / ((g + 2) * d) / d % d) (k / d / ((g + 2) * d) % d)
      (k / d % ((g + 2) * d)) (k % d) =
      accTR d W V g C Q T (k / d / ((g + 2) * d) / d / d) (k / d / ((g + 2) * d) / d % d) (k / d / ((g + 2) * d) % d)
      (k / d % ((g + 2) * d)) (k % d))) &&
  (List.range (d * d * ((g + 2) * d) * d)).all (fun k =>
    decide (accLL d W V g L (k / d / ((g + 2) * d)) (k / d % ((g + 2) * d)) (k % d) =
      accLR d W V g C T L (k / d / ((g + 2) * d)) (k / d % ((g + 2) * d)) (k % d)))

end

theorem enc_lt {A B a b : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B :=
  calc a * B + b < a * B + B := by omega
    _ = (a + 1) * B := by ring
    _ ≤ A * B := Nat.mul_le_mul_right _ ha

theorem accB_iff {d : ℕ} (hd : 0 < d) (W V : Mat) (g : ℕ) (C : Mat) (Q T : ℕ → ℕ → ℕ → Mat) (L : ℕ → Mat) :
    accB d W V g C Q T L = true ↔ Acc d W V g C Q T L := by
  set R := (g + 2) * d with hR
  have hRp : 0 < R := by rw [hR]; positivity
  unfold accB Acc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩ r hr
    refine ⟨fun μ hμ ν hν i hi j hj => ?_, fun i hi j hj => ?_⟩
    · have := h1 ((((r * d + μ) * d + ν) * R + i) * d + j)
        (enc_lt (enc_lt (enc_lt (enc_lt hr hμ) hν) hi) hj)
      simp only [← hR, idx_div hj, idx_mod hj, accTL, accTR] at this
      have e1 : (((r * d + μ) * d + ν) * R + i) / R = (r * d + μ) * d + ν := idx_div hi
      have e2 : (((r * d + μ) * d + ν) * R + i) % R = i := idx_mod hi
      rw [e1, e2, idx_div hν, idx_mod hν, idx_div hμ, idx_mod hμ] at this
      exact this
    · have := h2 ((r * R + i) * d + j) (enc_lt (enc_lt hr hi) hj)
      simp only [← hR, idx_div hj, idx_mod hj, accLL, accLR] at this
      have e1 : (r * R + i) / R = r := idx_div hi
      have e2 : (r * R + i) % R = i := idx_mod hi
      rw [e1, e2] at this
      exact this
  · intro h
    constructor
    · intro x hx
      have k1 : x / d < d * d * d * d * R := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have k2 : x / d / R < d * d * d * d := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have k3 : x / d / R / d < d * d * d := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have k4 : x / d / R / d / d < d * d := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      exact (h _ k4).1 _ (Nat.mod_lt _ hd) _ (Nat.mod_lt _ hd) _ (Nat.mod_lt _ hRp) _ (Nat.mod_lt _ hd)
    · intro x hx
      have k1 : x / d < d * d * R := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have k2 : x / d / R < d * d := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      exact (h _ k2).2 _ (Nat.mod_lt _ hRp) _ (Nat.mod_lt _ hd)

end PPADSIS.SubexpSIS.U6

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS.U6

theorem gl_bound (d g : ℕ) (hg : g ≤ d) : (g + 1) * lB d ≤ (d + 2) ^ 8 := by
  simp only [lB, mC, L0]
  calc (g + 1) * (2 * d * d * (2 * d * d * d))
      ≤ (d + 2) * ((d + 2) * (d + 2) * (d + 2) * ((d + 2) * (d + 2) * (d + 2) * (d + 2))) := by gcongr <;> omega
    _ = (d + 2) ^ 8 := by ring

section
variable {α : Type} [Coding α] [Inhabited α] {dd : α → ℕ} {L : α → List Unit} (hS : SzOK dd L) {W V : α → Mat}
  (hW : PM W) (hV : PM V) {g : α → ℕ} (hg : Poly g) (hgd : ∀ z, g z ≤ dd z) (hpos : ∀ z, 0 < dd z)
  (hsup : ∀ z, Sup (dd z) (mC (dd z)) (W z))
include hS hW hV hg hgd hpos hsup

theorem poly_accB {C : α → Mat} (hC : PM C) {Q T : α → ℕ → ℕ → ℕ → Mat} (hQ : PT3 Q) (hT : PT3 T) {Lt : α → ℕ → Mat}
    (hLt : PT1 Lt) : Poly (fun z => accB (dd z) (W z) (V z) (g z) (C z) (Q z) (T z) (Lt z)) := by
  unfold accB
  have hR : Poly (fun z => (g z + 2) * dd z) := mul_c (add_c hg (const_c 2)) hS.hd
  -- the `T` part, in the context `β = α × ℕ × ℕ × ℕ`
  have hb1 : Poly (fun y : α × ℕ × ℕ × ℕ => y.1) := Poly.fst
  have hS1 := hS.lift hb1
  have hbgT : PM (fun y : α × ℕ × ℕ × ℕ => mm ((g y.1 + 1) * lB (dd y.1)) (bg (dd y.1) (W y.1) (V y.1) (g y.1))
      (T y.1 y.2.1 y.2.2.1 y.2.2.2)) :=
    pm_mm (pm_bg hS1.hd hS1.hL hS1.hb (pm_comp hW hb1) (pm_comp hV hb1) (Poly.comp hg hb1) (fun y => hpos y.1) (fun y => hsup y.1))
      hT (mul_c (add_c (Poly.comp hg hb1) (const_c 1)) (poly_lB (α := _) hS1.hd hS1.hL hS1.hb)) hS1.hL
      (fun y => (gl_bound _ _ (hgd y.1)).trans (hS.hb y.1))
  have hr1 : Poly (fun y : α × ℕ × ℕ × ℕ => y.2.1) := Poly.comp Poly.fst Poly.snd
  have hμ1 : Poly (fun y : α × ℕ × ℕ × ℕ => y.2.2.1) := Poly.comp Poly.fst (Poly.comp Poly.snd Poly.snd)
  have hν1 : Poly (fun y : α × ℕ × ℕ × ℕ => y.2.2.2) := Poly.comp Poly.snd (Poly.comp Poly.snd Poly.snd)
  have hdR := pt_derR hS hW hV hT hg hgd hpos hsup
  unfold PT1 at hdR
  have hdR1 : PM (fun y : α × ℕ × ℕ × ℕ => derR (dd y.1) (W y.1) (V y.1) (g y.1) (T y.1) y.2.1) :=
    pm_comp (F := fun y : α × ℕ => derR (dd y.1) (W y.1) (V y.1) (g y.1) (T y.1) y.2) hdR (Poly.pair hb1 hr1)
  have hTR : PM (fun y : α × ℕ × ℕ × ℕ => vst (dd y.1) (mm (dd y.1) (C y.1) (Q y.1 y.2.1 y.2.2.1 y.2.2.2))
      (vst (g y.1 * dd y.1) 0 (-(mm (dd y.1) (E y.2.2.1 y.2.2.2) (derR (dd y.1) (W y.1) (V y.1) (g y.1) (T y.1) y.2.1))))) :=
    pm_vst (pm_mm (pm_comp hC hb1) hQ hS1.hd hS1.hL (bnd_d hS1.hd hS1.hL hS1.hb))
      (pm_vst pm_zero (pm_neg (pm_mm (pm_E hS1.hd hS1.hL hS1.hb hμ1 hν1) hdR1 hS1.hd hS1.hL (bnd_d hS1.hd hS1.hL hS1.hb)))
        (mul_c (Poly.comp hg hb1) hS1.hd)) hS1.hd
  -- flat index maps
  have hk : Poly (fun w : α × ℕ => w.2) := Poly.snd
  have hz : Poly (fun w : α × ℕ => w.1) := Poly.fst
  have hdz := Poly.comp hS.hd hz
  have hRz := Poly.comp hR hz
  have hidx : Poly (fun w : α × ℕ => (w.1, w.2 / dd w.1 / ((g w.1 + 2) * dd w.1) / dd w.1 / dd w.1,
      w.2 / dd w.1 / ((g w.1 + 2) * dd w.1) / dd w.1 % dd w.1, w.2 / dd w.1 / ((g w.1 + 2) * dd w.1) % dd w.1)) :=
    Poly.pair hz (Poly.pair (div_c (div_c (div_c (div_c hk hdz) hRz) hdz) hdz)
      (Poly.pair (mod_c (div_c (div_c (div_c hk hdz) hRz) hdz) hdz) (mod_c (div_c (div_c hk hdz) hRz) hdz)))
  have hiI := mod_c (div_c hk hdz) hRz
  have hjI := mod_c hk hdz
  have hpT : Poly (fun w : α × ℕ => decide (accTL (dd w.1) (W w.1) (V w.1) (g w.1) (T w.1)
      (w.2 / dd w.1 / ((g w.1 + 2) * dd w.1) / dd w.1 / dd w.1) (w.2 / dd w.1 / ((g w.1 + 2) * dd w.1) / dd w.1 % dd w.1)
      (w.2 / dd w.1 / ((g w.1 + 2) * dd w.1) % dd w.1) (w.2 / dd w.1 % ((g w.1 + 2) * dd w.1)) (w.2 % dd w.1) =
      accTR (dd w.1) (W w.1) (V w.1) (g w.1) (C w.1) (Q w.1) (T w.1)
      (w.2 / dd w.1 / ((g w.1 + 2) * dd w.1) / dd w.1 / dd w.1) (w.2 / dd w.1 / ((g w.1 + 2) * dd w.1) / dd w.1 % dd w.1)
      (w.2 / dd w.1 / ((g w.1 + 2) * dd w.1) % dd w.1) (w.2 / dd w.1 % ((g w.1 + 2) * dd w.1)) (w.2 % dd w.1))) :=
    ieq_c (pm_app hbgT hidx hiI hjI) (pm_app hTR hidx hiI hjI)
  -- the `L` part, in the context `α × ℕ`
  have hc1 : Poly (fun y : α × ℕ => y.1) := Poly.fst
  have hS2 := hS.lift hc1
  have hbgL : PM (fun y : α × ℕ => mm ((g y.1 + 1) * lB (dd y.1)) (bg (dd y.1) (W y.1) (V y.1) (g y.1)) (Lt y.1 y.2)) :=
    pm_mm (pm_bg hS2.hd hS2.hL hS2.hb (pm_comp hW hc1) (pm_comp hV hc1) (Poly.comp hg hc1) (fun y => hpos y.1) (fun y => hsup y.1))
      hLt (mul_c (add_c (Poly.comp hg hc1) (const_c 1)) (poly_lB (α := _) hS2.hd hS2.hL hS2.hb)) hS2.hL
      (fun y => (gl_bound _ _ (hgd y.1)).trans (hS.hb y.1))
  have hY := poly_derY hS hW hV hLt hg hgd hpos hsup
  have hLR : PM (fun y : α × ℕ => vst (dd y.1) (mm (dd y.1) (C y.1) (derR (dd y.1) (W y.1) (V y.1) (g y.1) (T y.1) y.2))
      (vst (g y.1 * dd y.1) 0 (-(sm (derY (dd y.1) (W y.1) (V y.1) (g y.1) (Lt y.1) y.2) (idm (dd y.1)))))) :=
    pm_vst (pm_mm (pm_comp hC hc1) hdR hS2.hd hS2.hL (bnd_d hS2.hd hS2.hL hS2.hb))
      (pm_vst pm_zero (pm_neg (pm_sm (pm_idm hS2.hd) hY)) (mul_c (Poly.comp hg hc1) hS2.hd)) hS2.hd
  have hidx2 : Poly (fun w : α × ℕ => (w.1, w.2 / dd w.1 / ((g w.1 + 2) * dd w.1))) :=
    Poly.pair hz (div_c (div_c hk hdz) hRz)
  have hpL : Poly (fun w : α × ℕ => decide (accLL (dd w.1) (W w.1) (V w.1) (g w.1) (Lt w.1) (w.2 / dd w.1 / ((g w.1 + 2) * dd w.1))
      (w.2 / dd w.1 % ((g w.1 + 2) * dd w.1)) (w.2 % dd w.1) =
      accLR (dd w.1) (W w.1) (V w.1) (g w.1) (C w.1) (T w.1) (Lt w.1) (w.2 / dd w.1 / ((g w.1 + 2) * dd w.1))
      (w.2 / dd w.1 % ((g w.1 + 2) * dd w.1)) (w.2 % dd w.1))) :=
    ieq_c (pm_app hbgL hidx2 hiI hjI) (pm_app hLR hidx2 hiI hjI)
  have hwit : ∀ z, dd z * dd z * dd z * dd z * ((g z + 2) * dd z) * dd z ≤ (L z).length := by
    intro z; refine le_trans ?_ (hS.hb z); have := hgd z
    calc dd z * dd z * dd z * dd z * ((g z + 2) * dd z) * dd z
        ≤ (dd z + 2) * (dd z + 2) * (dd z + 2) * (dd z + 2) * ((dd z + 2) * (dd z + 2)) * (dd z + 2) := by gcongr <;> omega
      _ ≤ (dd z + 2) ^ 8 := by
          calc _ = (dd z + 2) ^ 7 := by ring
            _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hwit2 : ∀ z, dd z * dd z * ((g z + 2) * dd z) * dd z ≤ (L z).length := by
    intro z; refine le_trans ?_ (hwit z)
    calc dd z * dd z * ((g z + 2) * dd z) * dd z = 1 * 1 * (dd z * dd z * ((g z + 2) * dd z) * dd z) := by ring
      _ ≤ dd z * dd z * (dd z * dd z * ((g z + 2) * dd z) * dd z) := by
          gcongr <;> exact hpos z
      _ = _ := by ring
  exact Poly.comp Poly.bool_and (Poly.pair
    (all_range_c hpT (mul_c (mul_c (mul_c (mul_c (mul_c hS.hd hS.hd) hS.hd) hS.hd) hR) hS.hd) hS.hL hwit)
    (all_range_c hpL (mul_c (mul_c (mul_c hS.hd hS.hd) hR) hS.hd) hS.hL hwit2))

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_fold -/
section

/-! # Corollary 6.16, part 29: clamped table folds are polynomial-time -/

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset

/-- Clamp a flat table: keep it if it has `E` entries all bounded by `Bd`, else zero it. -/
def clampL (E Bd : ℕ) (T : List ℤ) : List ℤ :=
  if T.length = E ∧ T.all (fun x => decide (x.natAbs ≤ Bd)) then T else List.replicate E 0

theorem clampL_eq (E Bd : ℕ) (T : List ℤ) (h1 : T.length = E) (h2 : ∀ x ∈ T, x.natAbs ≤ Bd) : clampL E Bd T = T := by
  unfold clampL; rw [if_pos ⟨h1, by simpa using h2⟩]

theorem clampL_len (E Bd : ℕ) (T : List ℤ) : (enc (clampL E Bd T)).length ≤ E * (2 * (3 + Nat.size Bd) + 1) := by
  unfold clampL
  split_ifs with h
  · rw [← h.1]
    refine EncodedList.length_bound _ _ _ (fun x hx => ?_)
    show (enc x).length ≤ _
    rw [int_enc_len]
    have := (List.all_eq_true.1 h.2) x hx
    simp at this
    have := Nat.size_le_size this; omega
  · refine (EncodedList.length_bound _ _ (3 + Nat.size Bd) (fun x hx => ?_)).trans (by simp)
    rw [List.mem_replicate] at hx; rw [hx.2]
    show (enc (0 : ℤ)).length ≤ _
    rw [int_enc_len]; simp

section
variable {α β : Type} [Coding α] [Coding β] [Inhabited β]

theorem poly_clampL [Inhabited α] {E Bd : α → ℕ} (hE : Poly E) (hB : Poly Bd) {T : α → List ℤ} (hT : Poly T)
    {Wt : α → List Unit} (hWt : Poly Wt) (hEW : ∀ a, E a ≤ (Wt a).length) :
    Poly (fun a => clampL (E a) (Bd a) (T a)) := by
  unfold clampL
  have hall : Poly (fun a => (T a).all (fun x => decide (x.natAbs ≤ Bd a))) := by
    have e : (fun a => (T a).all (fun x => decide (x.natAbs ≤ Bd a))) =
        fun a => ((T a).filter (fun x => !decide (x.natAbs ≤ Bd a))).isEmpty := by
      funext a; rw [Bool.eq_iff_iff, List.all_eq_true, List.isEmpty_iff, List.filter_eq_nil_iff]; simp
    rw [e]
    exact Poly.comp Poly.list_empty (Poly.list_filter (Poly.comp Poly.bool_not
      (Poly.nat_le_comp (inatAbs_c Poly.snd) (Poly.comp hB Poly.fst))) hT)
  have hrep : Poly (fun a => List.replicate (E a) (0 : ℤ)) := by
    have e : (fun a => List.replicate (E a) (0 : ℤ)) = fun a => (List.range (E a)).map (fun _ => (0 : ℤ)) := by
      funext a; simp [List.map_const']
    rw [e]
    exact Poly.list_map (f := fun (_ : α) (_ : ℕ) => (0 : ℤ)) (const_c 0) (range_bd_c hE hWt hEW)
  exact Poly.ite_prop (and_c (Poly.nat_eq_comp (len_c hT) hE) (eqtrue_c hall)) hT hrep

theorem unit_list_enc (l : List Unit) : l.length ≤ (enc l).length := by
  show l.length ≤ (encodeList enc l).length
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [encodeList, List.length_append, quote_length, List.length_cons]; omega

theorem nat_size_enc (n : ℕ) : Nat.size n ≤ (enc n).length := by
  show Nat.size n ≤ (Nat.bits n).length; rw [Nat.size_eq_bits_len]

/-- **Clamped table folds are polynomial-time.** -/
theorem fold_clamp_c [Inhabited α] {op : α → List ℤ → β → List ℤ}
    (hop : Poly (fun p : α × (List ℤ × β) => op p.1 p.2.1 p.2.2)) {xs : α → List β} (hxs : Poly xs)
    {g0 : α → List ℤ} (hg0 : Poly g0) {E Bd : α → ℕ} (hE : Poly E) (hB : Poly Bd)
    {Wt : α → List Unit} (hWt : Poly Wt) (hEW : ∀ a, E a ≤ (Wt a).length) :
    Poly (fun a => (xs a).foldl (fun acc b => clampL (E a) (Bd a) (op a acc b)) (clampL (E a) (Bd a) (g0 a))) := by
  obtain ⟨PW⟩ := hWt
  obtain ⟨PB⟩ := hB
  refine FptBridge.poly_foldl (B := PW.sizeBound * (2 * (3 + PB.sizeBound) + 1))
    (poly_clampL (Poly.comp hE Poly.fst) (Poly.comp ⟨PB⟩ Poly.fst) hop (Poly.comp ⟨PW⟩ Poly.fst) (fun p => hEW p.1))
    hxs (poly_clampL hE ⟨PB⟩ hg0 ⟨PW⟩ hEW) ?_
  intro a pre suf _
  have hgen : ∀ T, (enc (clampL (E a) (Bd a) T)).length ≤ (PW.sizeBound * (2 * (3 + PB.sizeBound) + 1)).eval (enc a).length := by
    intro T
    refine (clampL_len _ _ T).trans ?_
    have h3 : (2 * (3 + PB.sizeBound) + 1 : Polynomial ℕ).eval (enc a).length =
        2 * (3 + PB.sizeBound.eval (enc a).length) + 1 := by simp
    rw [Polynomial.eval_mul, h3]
    have h1 : E a ≤ PW.sizeBound.eval (enc a).length := (hEW a).trans ((unit_list_enc _).trans (PW.length_bound a))
    have h2 : Nat.size (Bd a) ≤ PB.sizeBound.eval (enc a).length := (nat_size_enc _).trans (PB.length_bound a)
    exact Nat.mul_le_mul h1 (by omega)
  rcases List.eq_nil_or_concat pre with rfl | ⟨L', b, rfl⟩
  · exact hgen _
  · rw [List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact hgen _

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.C2_descent -/
section

namespace PPADSIS.SubexpSIS.Pebble

/-! ### Closed-form descent for `up` -/








/-! ### Closed-form descent for `sched` -/






/-! ### The descent as an iterated state machine -/


/-- The state: phase (0 schedule, 1 `up`, 2 done), base `a`, remaining length, the depth as a unary
list, the step counter, and the pebbles found so far. -/
abbrev DS := ℕ × ℕ × ℕ × List Unit × ℕ × List ℕ

/-- One step of the descent. -/
def dstep (s : DS) : DS :=
  if s.1 = 0 then
    if s.2.2.1 = 0 then (2, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2)
    else if s.2.2.2.2.1 ≤ 3 ^ (Nat.size s.2.2.1 - 1) then
      (1, s.2.1, s.2.2.1, List.replicate (Nat.size s.2.2.1 - 1) (), s.2.2.2.2.1, s.2.2.2.2.2)
    else (0, s.2.1 + 2 ^ (Nat.size s.2.2.1 - 1), s.2.2.1 - 2 ^ (Nat.size s.2.2.1 - 1), s.2.2.2.1,
      s.2.2.2.2.1 - 3 ^ (Nat.size s.2.2.1 - 1), s.2.2.2.2.2 ++ [s.2.1 + 2 ^ (Nat.size s.2.2.1 - 1)])
  else if s.1 = 1 then
    if s.2.2.2.1.length = 0 then
      (2, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2 ++ (if s.2.2.2.2.1 = 0 then [] else [s.2.1 + 1]))
    else if s.2.2.2.2.1 ≤ 3 ^ s.2.2.2.1.tail.length then
      (1, s.2.1, s.2.2.1, s.2.2.2.1.tail, s.2.2.2.2.1, s.2.2.2.2.2)
    else if s.2.2.2.2.1 ≤ 2 * 3 ^ s.2.2.2.1.tail.length then
      (1, s.2.1 + 2 ^ s.2.2.2.1.tail.length, s.2.2.1, s.2.2.2.1.tail, s.2.2.2.2.1 - 3 ^ s.2.2.2.1.tail.length,
        s.2.2.2.2.2 ++ [s.2.1 + 2 ^ s.2.2.2.1.tail.length])
    else (1, s.2.1, s.2.2.1, s.2.2.2.1.tail, 3 * 3 ^ s.2.2.2.1.tail.length - s.2.2.2.2.1,
      s.2.2.2.2.2 ++ [s.2.1 + 2 ^ s.2.2.2.1.length])
  else s




/-- **The pebble set by iteration.** -/
def cfgIt (L k : ℕ) : List ℕ := 0 :: (dstep^[2 * Nat.size L + 2] (0, 0, L, [], k, [])).2.2.2.2.2


end PPADSIS.SubexpSIS.Pebble

end

/-! ## Solutions.C2_poly -/
section

namespace PPADSIS.SubexpSIS.Pebble
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile

section PowPoly
variable {α : Type} [Coding α]








end PowPoly

attribute [fun_prop] and_c cons_c min_c max_c fst_c snd_c getD_cc eqtrue_c



/-! ### The run invariant -/






/-! ### Encoding sizes and the polynomial-time descent -/

theorem bits_len (n : ℕ) : (Nat.bits n).length = Nat.size n := by rw [Nat.size_eq_bits_len]

theorem enc_list_le {β : Type} (e : β → List Bool) (l : List β) (M : ℕ) (h : ∀ x ∈ l, (e x).length ≤ M) :
    (encodeList e l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp [encodeList]
  | cons x l ih =>
    rw [EncodedList.cons_length]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons]; nlinarith


theorem enc_pair_len {α β : Type} [Coding α] [Coding β] (x : α × β) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length := encodePair_length enc enc x
theorem enc_nat_len (n : ℕ) : (enc n).length = Nat.size n := bits_len n





end PPADSIS.SubexpSIS.Pebble

end

/-! ## Solutions.C3_parse -/
section

/-! # Parsing the self-delimiting codes `encNat` and `encStr` in polynomial time -/

namespace PPADSIS.SubexpSIS.Parse
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile

/-- Number of `(true, b)` pairs before the terminating `false`. -/
def pCnt (w : List Bool) : ℕ := (List.range (w.length + 1)).findIdx (fun j => !(w[2 * j]?.getD false))
/-- The bits carried by those pairs. -/
def pBits (w : List Bool) : List Bool := (List.range (pCnt w)).map (fun j => w[2 * j + 1]?.getD false)
/-- Length of the leading code. -/
def pLen (w : List Bool) : ℕ := 2 * pCnt w + 1
def natVal (w : List Bool) : ℕ := Word.value (pBits w)

theorem pair_get (x rest : List Bool) :
    (∀ j < x.length, (x.flatMap (fun b => [true, b]) ++ rest)[2 * j]? = some true ∧
      (x.flatMap (fun b => [true, b]) ++ rest)[2 * j + 1]? = x[j]?) ∧
    ∀ i, (x.flatMap (fun b => [true, b]) ++ rest)[2 * x.length + i]? = rest[i]? := by
  induction x with
  | nil => simp
  | cons b x ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun j hj => ?_, fun i => ?_⟩
    · cases j with
      | zero => simp
      | succ j =>
        have := h1 j (by simpa using hj)
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc] at this ⊢
        rw [show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 1 + 1 + 1 = 2 * j + 1 + 2 by ring]
        simp only [List.getElem?_cons_succ, List.length_cons, List.getElem?_cons_succ] at *
        simpa [List.append_assoc] using this
    · have := h2 i
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc, List.length_cons] at this ⊢
      rw [show 2 * (x.length + 1) + i = 2 * x.length + i + 1 + 1 by ring]
      simpa [List.append_assoc] using this

theorem enc_get (x rest : List Bool) :
    (∀ j < x.length, (encStr x ++ rest)[2 * j]? = some true ∧ (encStr x ++ rest)[2 * j + 1]? = x[j]?) ∧
    (encStr x ++ rest)[2 * x.length]? = some false ∧
    ∀ i, (encStr x ++ rest)[2 * x.length + 1 + i]? = rest[i]? := by
  obtain ⟨h1, h2⟩ := pair_get x (false :: rest)
  unfold encStr
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨h1, by simpa using h2 0, fun i => by rw [show 2 * x.length + 1 + i = 2 * x.length + (i + 1) by ring, h2]; simp⟩

theorem pCnt_enc (x rest : List Bool) : pCnt (encStr x ++ rest) = x.length := by
  obtain ⟨h1, h2, -⟩ := enc_get x rest
  unfold pCnt
  have hlen : x.length < (List.range ((encStr x ++ rest).length + 1)).length := by
    simp [encStr]; omega
  rw [List.findIdx_eq hlen]
  refine ⟨by simp [h2], fun j hj => ?_⟩
  have := (h1 j (by simpa using hj)).1
  simp [this]

theorem pBits_enc (x rest : List Bool) : pBits (encStr x ++ rest) = x := by
  obtain ⟨h1, -, -⟩ := enc_get x rest
  unfold pBits; rw [pCnt_enc]
  apply List.ext_getElem (by simp)
  intro j hj _
  simp at hj
  simp [(h1 j hj).2, hj]

theorem drop_enc (x rest : List Bool) : (encStr x ++ rest).drop (pLen (encStr x ++ rest)) = rest := by
  unfold pLen; rw [pCnt_enc]
  have : (encStr x).length = 2 * x.length + 1 := by simp [encStr]; ring
  rw [← this, List.drop_left]

theorem encNat_eq (a : ℕ) : encNat a = encStr (Nat.bits a) := rfl

theorem natVal_enc (a : ℕ) (rest : List Bool) : natVal (encNat a ++ rest) = a := by
  rw [encNat_eq, natVal, pBits_enc, Word.value_bits]

attribute [fun_prop] range_c

section P
variable {α : Type} [Coding α]

theorem range_succ_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => List.range ((w x).length + 1)) := by
  have e : (fun x => List.range ((w x).length + 1)) = fun x => List.range ((w x) ++ [false]).length := by
    funext x; simp
  rw [e]; exact range_c (app_c hw (const_c _))

theorem take_c {β : Type} [Coding β] [Inhabited β] {l : α → List β} {n : α → ℕ} (hl : Poly l) (hn : Poly n) :
    Poly (fun x => (l x).take (n x)) := Poly.comp QMCNumericRuntime.parser_take_poly (Poly.pair hl hn)

theorem drop_c {β : Type} [Coding β] [Inhabited β] {l : α → List β} {n : α → ℕ} (hl : Poly l) (hn : Poly n) :
    Poly (fun x => (l x).drop (n x)) := Poly.comp QMCNumericRuntime.parser_drop_poly (Poly.pair hl hn)

@[fun_prop] theorem pCnt_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => pCnt (w x)) := by
  unfold pCnt
  exact Poly.list_findIdx (f := fun x (j : ℕ) => !((w x)[2 * j]?.getD false)) (by fun_prop) (range_succ_c hw)

theorem pCnt_le (w : List Bool) : pCnt w ≤ w.length + 1 := by
  unfold pCnt
  have := List.findIdx_le_length (p := fun j => !(w[2 * j]?.getD false)) (xs := List.range (w.length + 1))
  simpa using this

@[fun_prop] theorem pBits_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => pBits (w x)) := by
  have e : (fun x => pBits (w x)) = fun x =>
      ((List.range ((w x).length + 1)).take (pCnt (w x))).map (fun j => (w x)[2 * j + 1]?.getD false) := by
    funext x; unfold pBits; rw [List.take_range, min_eq_left (pCnt_le _)]
  rw [e]
  exact Poly.list_map (f := fun x (j : ℕ) => (w x)[2 * j + 1]?.getD false) (by fun_prop)
    (take_c (range_succ_c hw) (pCnt_c hw))

@[fun_prop] theorem pLen_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => pLen (w x)) := by
  unfold pLen; fun_prop

@[fun_prop] theorem natVal_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => natVal (w x)) := by
  unfold natVal
  exact Poly.comp ⟨BooleanLists.valueProgram⟩ (pBits_c hw)

end P

/-! ### Sequences of tokens -/

/-- One step of the token scan: record the current position and jump over the token there
(positions are capped at the length of the word). -/
def seqStep (tl : List Bool → ℕ) (w : List Bool) (s : ℕ × List ℕ) : ℕ × List ℕ :=
  (min (s.1 + tl (w.drop s.1)) w.length, s.2 ++ [s.1])

/-- The start positions of `k` consecutive tokens beginning at `p0` (at most `|w|` of them). -/
def seqPos (tl : List Bool → ℕ) (w : List Bool) (p0 k : ℕ) : ℕ × List ℕ :=
  ((w.take k).map (fun _ => ())).foldl (fun s _ => seqStep tl w s) (min p0 w.length, [])

theorem seq_fold {β : Type} (tl : List Bool → ℕ) (dec : List Bool → β) :
    ∀ (ts : List (List Bool)) (pre rest : List Bool) (acc : List ℕ),
      (∀ t ∈ ts, ∀ r, dec (t ++ r) = dec t ∧ tl (t ++ r) = t.length) →
      let w := pre ++ ts.flatten ++ rest
      let s := (List.replicate ts.length ()).foldl (fun s _ => seqStep tl w s) (pre.length, acc)
      s.1 = pre.length + ts.flatten.length ∧
        s.2.map (fun p => dec (w.drop p)) = acc.map (fun p => dec (w.drop p)) ++ ts.map dec
  | [], pre, rest, acc, _ => by simp
  | t :: ts, pre, rest, acc, hts => by
    intro w s
    have ht := hts t (by simp)
    have hw : w = (pre ++ t) ++ ts.flatten ++ rest := by simp [w]
    have hd : w.drop pre.length = t ++ (ts.flatten ++ rest) := by simp [w]
    have hstep : seqStep tl w (pre.length, acc) = ((pre ++ t).length, acc ++ [pre.length]) := by
      unfold seqStep
      rw [hd, (ht _).2]; simp [w]
    have ih := seq_fold tl dec ts (pre ++ t) rest (acc ++ [pre.length]) (fun t' h' => hts t' (by simp [h']))
    simp only at ih
    rw [← hw] at ih
    have hs : s = (List.replicate ts.length ()).foldl (fun s _ => seqStep tl w s)
        ((pre ++ t).length, acc ++ [pre.length]) := by
      simp only [s, List.length_cons, List.replicate_succ, List.foldl_cons, hstep]
    rw [hs]
    refine ⟨by rw [ih.1]; simp; ring, ?_⟩
    rw [ih.2]
    simp [hd, (ht _).1]

theorem seqPos_spec {β : Type} (tl : List Bool → ℕ) (dec : List Bool → β)
    (ts : List (List Bool)) (hts : ∀ t ∈ ts, ∀ r, dec (t ++ r) = dec t ∧ tl (t ++ r) = t.length)
    (hne : ∀ t ∈ ts, t ≠ []) (pre rest : List Bool) :
    let w := pre ++ ts.flatten ++ rest
    (seqPos tl w pre.length ts.length).1 = pre.length + ts.flatten.length ∧
      (seqPos tl w pre.length ts.length).2.map (fun p => dec (w.drop p)) = ts.map dec := by
  intro w
  have hk : ts.length ≤ ts.flatten.length := by
    clear hts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have := List.length_pos_iff.2 (hne t (by simp))
      have := ih (fun t' ht' => hne t' (by simp [ht']))
      simp only [List.flatten_cons, List.length_append, List.length_cons]; omega
  have hrep : (w.take ts.length).map (fun _ => ()) = List.replicate ts.length () := by
    rw [List.map_const', List.length_take]; congr 1; simp only [w, List.length_append]; omega
  have hmin : min pre.length w.length = pre.length := by simp only [w, List.length_append]; omega
  unfold seqPos; rw [hrep, hmin]
  have := seq_fold tl dec ts pre rest [] hts
  simp only at this
  have hw : w = pre ++ (ts.flatten ++ rest) := by simp [w]
  rw [hw]
  simpa using this

section SP
variable {α : Type} [Coding α]

theorem enc_bool_list (l : List Bool) : (enc l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show (encodeList enc (b :: l)).length = _
    rw [EncodedList.cons_length]; change _ + (enc l).length = _; rw [ih]; simp [enc, Coding.encode, encodeBool]; ring

theorem seqPos_poly (tl : List Bool → ℕ) (htl : Poly tl) :
    Poly (fun a : List Bool × ℕ × ℕ => seqPos tl a.1 a.2.1 a.2.2) := by
  unfold seqPos
  have hst : Poly (fun p : (List Bool × ℕ × ℕ) × ((ℕ × List ℕ) × Unit) => seqStep tl p.1.1 p.2.1) := by
    unfold seqStep
    have h1 : Poly (fun p : (List Bool × ℕ × ℕ) × ((ℕ × List ℕ) × Unit) => tl (p.1.1.drop p.2.1.1)) :=
      Poly.comp htl (drop_c (by fun_prop) (by fun_prop))
    refine Poly.pair (min_c (add_c (by fun_prop) h1) (len_c (by fun_prop))) (app_c (by fun_prop) (cons_c (by fun_prop) (const_c [])))
  refine FptBridge.poly_foldl (op := fun (a : List Bool × ℕ × ℕ) s (_ : Unit) => seqStep tl a.1 s) hst
    (Poly.list_map (f := fun (_ : List Bool × ℕ × ℕ) (_ : Bool) => ()) (const_c ())
      (take_c (by fun_prop) (by fun_prop))) (by fun_prop) ((Polynomial.X + 2) ^ 3) ?_
  intro a pre suf hps
  -- invariant: position ≤ |w|, all recorded positions ≤ |w|, at most |pre| of them
  have inv : ∀ (l : List Unit), l.length ≤ a.1.length →
      let s := l.foldl (fun s _ => seqStep tl a.1 s) (min a.2.1 a.1.length, [])
      s.1 ≤ a.1.length ∧ (∀ p ∈ s.2, p ≤ a.1.length) ∧ s.2.length = l.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _; simp
    | append_singleton l u ih =>
      intro hl
      simp only [List.length_append, List.length_singleton] at hl
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set s0 := List.foldl (fun s x => seqStep tl a.1 s) (min a.2.1 a.1.length, []) l
      have e : seqStep tl a.1 s0 = (min (s0.1 + tl (a.1.drop s0.1)) a.1.length, s0.2 ++ [s0.1]) := rfl
      rw [e]
      refine ⟨min_le_right _ _, fun p hp => ?_, by simp [h3]⟩
      rcases List.mem_append.1 hp with hp | hp
      · exact h2 p hp
      · simp at hp; omega
  have hlen : pre.length ≤ a.1.length := by
    have := congrArg List.length hps; simp at this; omega
  obtain ⟨h1, h2, h3⟩ := inv pre hlen
  set s := pre.foldl (fun s _ => seqStep tl a.1 s) (min a.2.1 a.1.length, [])
  have hw : a.1.length ≤ (enc a).length := by
    have e1 : (enc a).length = 2 * (enc a.1).length + 1 + (enc a.2).length := Pebble.enc_pair_len a
    have e2 := enc_bool_list a.1
    omega
  have hsz : Nat.size a.1.length ≤ a.1.length := by
    rw [Nat.size_le]; exact Nat.lt_two_pow_self
  have hp : ∀ p ∈ s.2, (enc p).length ≤ a.1.length := fun p hp =>
    (Pebble.enc_nat_len p).trans_le ((Nat.size_le_size (h2 p hp)).trans hsz)
  have hl := Pebble.enc_list_le Nat.bits s.2 a.1.length hp
  have e : (enc s).length = 2 * Nat.size s.1 + 1 + (encodeList Nat.bits s.2).length := by
    rw [Pebble.enc_pair_len, Pebble.enc_nat_len]; rfl
  have hs1 : Nat.size s.1 ≤ a.1.length := (Nat.size_le_size h1).trans hsz
  rw [e]
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
  set n := (enc a).length
  have : s.2.length * (2 * a.1.length + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

end SP
end PPADSIS.SubexpSIS.Parse

end

/-! ## Solutions.C3_circ -/
section

/-! # Parsing and evaluating circuit descriptions in polynomial time -/

namespace PPADSIS.SubexpSIS.Parse
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile

theorem pLen_enc (a : ℕ) (r : List Bool) : pLen (encNat a ++ r) = (encNat a).length := by
  rw [encNat_eq, pLen, pCnt_enc]; simp [encStr]; ring

theorem natVal_enc' (a : ℕ) (r : List Bool) : natVal (encNat a ++ r) = a := natVal_enc a r

theorem encNat_ne (a : ℕ) : encNat a ≠ [] := by simp [encNat]

/-- A gate as a triple `(tag, i, j)`. -/
def gRep : Gate → ℕ × ℕ × ℕ
  | .const b => (0, if b then 1 else 0, 0)
  | .not i => (1, i, 0)
  | .and i j => (2, i, j)
  | .or i j => (3, i, j)

def gTag (w : List Bool) : ℕ :=
  if w[0]?.getD false then (if w[1]?.getD false then 3 else 2) else (if w[1]?.getD false then 1 else 0)

def gTok (w : List Bool) : ℕ × ℕ × ℕ :=
  if gTag w = 0 then (0, if w[2]?.getD false then 1 else 0, 0)
  else (gTag w, natVal (w.drop 2), if gTag w = 1 then 0 else natVal (w.drop (2 + pLen (w.drop 2))))

def gLen (w : List Bool) : ℕ :=
  if gTag w = 0 then 3 else if gTag w = 1 then 2 + pLen (w.drop 2)
  else 2 + pLen (w.drop 2) + pLen (w.drop (2 + pLen (w.drop 2)))

theorem gate_tok (g : Gate) (r : List Bool) :
    gTok (g.enc ++ r) = gRep g ∧ gLen (g.enc ++ r) = g.enc.length := by
  cases g with
  | const b => cases b <;> simp [gTok, gLen, gTag, Gate.enc, gRep]
  | not i =>
    have e : (Gate.not i).enc ++ r = [false, true] ++ (encNat i ++ r) := by simp [Gate.enc]
    rw [e]
    simp only [gTok, gLen, gTag, gRep, Gate.enc]
    simp [pLen_enc, natVal_enc']; ring
  | and i j =>
    have e : (Gate.and i j).enc ++ r = [true, false] ++ (encNat i ++ (encNat j ++ r)) := by simp [Gate.enc]
    rw [e]
    have hd : ∀ (c d : Bool), List.drop (2 + (encNat i).length) (c :: d :: (encNat i ++ (encNat j ++ r))) = encNat j ++ r := by
      intro c d
      rw [show c :: d :: (encNat i ++ (encNat j ++ r)) = ([c, d] ++ encNat i) ++ (encNat j ++ r) by simp,
        show 2 + (encNat i).length = ([c, d] ++ encNat i).length by simp; ring, List.drop_left]
    simp only [gTok, gLen, gTag, gRep, Gate.enc]
    simp [pLen_enc, natVal_enc', hd]; ring
  | or i j =>
    have e : (Gate.or i j).enc ++ r = [true, true] ++ (encNat i ++ (encNat j ++ r)) := by simp [Gate.enc]
    rw [e]
    have hd : ∀ (c d : Bool), List.drop (2 + (encNat i).length) (c :: d :: (encNat i ++ (encNat j ++ r))) = encNat j ++ r := by
      intro c d
      rw [show c :: d :: (encNat i ++ (encNat j ++ r)) = ([c, d] ++ encNat i) ++ (encNat j ++ r) by simp,
        show 2 + (encNat i).length = ([c, d] ++ encNat i).length by simp; ring, List.drop_left]
    simp only [gTok, gLen, gTag, gRep, Gate.enc]
    simp [pLen_enc, natVal_enc', hd]; ring

theorem gate_ne (g : Gate) : g.enc ≠ [] := by cases g <;> simp [Gate.enc]

/-- A parsed circuit: inputs, gates as triples, outputs. -/
abbrev CR := ℕ × List (ℕ × ℕ × ℕ) × List ℕ

def cRep (C : Circuit) : CR := (C.nIn, C.gates.map gRep, C.outs)

/-- Parse a circuit description at the front of `w`; also return the length read. -/
def parseC (w : List Bool) : CR × ℕ :=
  let p1 := pLen w
  let p2 := p1 + pLen (w.drop p1)
  let sg := seqPos gLen w p2 (natVal (w.drop p1))
  let p4 := sg.1 + pLen (w.drop sg.1)
  let so := seqPos pLen w p4 (natVal (w.drop sg.1))
  ((natVal w, sg.2.map (fun p => gTok (w.drop p)), so.2.map (fun p => natVal (w.drop p))), so.1)

theorem parseC_enc (C : Circuit) (r : List Bool) : parseC (C.enc ++ r) = (cRep C, C.enc.length) := by
  set ng := C.gates.length
  set gs := C.gates.map Gate.enc
  set os := C.outs.map encNat
  have hgs : C.gates.flatMap Gate.enc = gs.flatten := by simp [gs, List.flatMap]
  have hos : C.outs.flatMap encNat = os.flatten := by simp [os, List.flatMap]
  set w := C.enc ++ r with hw
  have hw1 : w = encNat C.nIn ++ (encNat ng ++ (gs.flatten ++ (encNat C.outs.length ++ (os.flatten ++ r)))) := by
    simp [w, Circuit.enc, hgs, hos, ng]
  -- gate tokens
  have hG := seqPos_spec gLen gTok gs
    (by intro t ht r'; simp only [gs, List.mem_map] at ht; obtain ⟨g, -, rfl⟩ := ht
        exact ⟨by rw [(gate_tok g r').1, ← (gate_tok g []).1, List.append_nil], (gate_tok g r').2⟩)
    (by intro t ht; simp only [gs, List.mem_map] at ht; obtain ⟨g, -, rfl⟩ := ht; exact gate_ne g)
    (encNat C.nIn ++ encNat ng) (encNat C.outs.length ++ (os.flatten ++ r))
  have hO := seqPos_spec pLen natVal os
    (by intro t ht r'; simp only [os, List.mem_map] at ht; obtain ⟨o, -, rfl⟩ := ht
        exact ⟨by rw [natVal_enc', ← List.append_nil (encNat o), natVal_enc'], by rw [pLen_enc]⟩)
    (by intro t ht; simp only [os, List.mem_map] at ht; obtain ⟨o, -, rfl⟩ := ht; exact encNat_ne o)
    (encNat C.nIn ++ encNat ng ++ gs.flatten ++ encNat C.outs.length) r
  simp only at hG hO
  have ew1 : encNat C.nIn ++ encNat ng ++ gs.flatten ++ (encNat C.outs.length ++ (os.flatten ++ r)) = w := by
    rw [hw1]; simp
  have ew2 : encNat C.nIn ++ encNat ng ++ gs.flatten ++ encNat C.outs.length ++ os.flatten ++ r = w := by
    rw [hw1]; simp
  rw [ew1] at hG; rw [ew2] at hO
  have hgl : gs.length = ng := by simp [gs, ng]
  have hol : os.length = C.outs.length := by simp [os]
  rw [hgl] at hG; rw [hol] at hO
  -- the reads
  have d1 : pLen w = (encNat C.nIn).length := by rw [hw1, pLen_enc]
  have d1' : w.drop (encNat C.nIn).length = encNat ng ++ (gs.flatten ++ (encNat C.outs.length ++ (os.flatten ++ r))) := by
    rw [hw1, List.drop_left]
  have d2 : pLen (w.drop (encNat C.nIn).length) = (encNat ng).length := by rw [d1', pLen_enc]
  have v2 : natVal (w.drop (encNat C.nIn).length) = ng := by rw [d1', natVal_enc']
  have hp3 : (encNat C.nIn ++ encNat ng).length + gs.flatten.length =
      (encNat C.nIn ++ encNat ng ++ gs.flatten).length := by simp only [List.length_append]
  have d3 : w.drop (encNat C.nIn ++ encNat ng ++ gs.flatten).length = encNat C.outs.length ++ (os.flatten ++ r) := by
    rw [← ew1, List.drop_left]
  have hp5 : (encNat C.nIn ++ encNat ng ++ gs.flatten).length + (encNat C.outs.length).length =
      (encNat C.nIn ++ encNat ng ++ gs.flatten ++ encNat C.outs.length).length := by simp only [List.length_append]
  unfold parseC
  simp only [d1, d2, v2]
  rw [show (encNat C.nIn).length + (encNat ng).length = (encNat C.nIn ++ encNat ng).length by simp]
  rw [hG.1, hp3, d3, pLen_enc, natVal_enc', hp5, hO.1, hG.2, hO.2]
  simp only [cRep, gs, os, List.map_map, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hw1, natVal_enc']
  · apply List.map_congr_left; intro g _
    simp only [Function.comp]; rw [← (gate_tok g []).1, List.append_nil]
  · conv_rhs => rw [← List.map_id C.outs]
    apply List.map_congr_left; intro o _
    simp only [Function.comp, id]; rw [← List.append_nil (encNat o), natVal_enc']
  · simp [Circuit.enc, hgs, hos, gs, os, ng]; ring


/-! ### Polynomial time of the parser -/

section PC
variable {α : Type} [Coding α]

@[fun_prop] theorem gTag_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => gTag (w x)) := by
  unfold gTag; fun_prop

@[fun_prop] theorem gTok_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => gTok (w x)) := by
  unfold gTok
  have h2 : Poly (fun x => (w x).drop 2) := drop_c hw (const_c 2)
  have h3 : Poly (fun x => (w x).drop (2 + pLen ((w x).drop 2))) := drop_c hw (by fun_prop)
  fun_prop

@[fun_prop] theorem gLen_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => gLen (w x)) := by
  unfold gLen
  have h2 : Poly (fun x => (w x).drop 2) := drop_c hw (const_c 2)
  have h3 : Poly (fun x => (w x).drop (2 + pLen ((w x).drop 2))) := drop_c hw (by fun_prop)
  fun_prop

theorem seqPos_c (tl : List Bool → ℕ) (htl : Poly tl) {w : α → List Bool} {p k : α → ℕ}
    (hw : Poly w) (hp : Poly p) (hk : Poly k) : Poly (fun x => seqPos tl (w x) (p x) (k x)) :=
  Poly.comp (f := fun a : List Bool × ℕ × ℕ => seqPos tl a.1 a.2.1 a.2.2) (seqPos_poly tl htl)
    (Poly.pair hw (Poly.pair hp hk))

end PC

def gStart (w : List Bool) : ℕ := pLen w + pLen (w.drop (pLen w))
def sgOf (w : List Bool) : ℕ × List ℕ := seqPos gLen w (gStart w) (natVal (w.drop (pLen w)))
def oStart (w : List Bool) : ℕ := (sgOf w).1 + pLen (w.drop (sgOf w).1)
def soOf (w : List Bool) : ℕ × List ℕ := seqPos pLen w (oStart w) (natVal (w.drop (sgOf w).1))

theorem parseC_eq (w : List Bool) : parseC w =
    ((natVal w, (sgOf w).2.map (fun p => gTok (w.drop p)), (soOf w).2.map (fun p => natVal (w.drop p))), (soOf w).1) :=
  rfl

theorem dropPL_poly : Poly (fun w : List Bool => w.drop (pLen w)) := drop_c Poly.identity (pLen_c Poly.identity)
theorem gStart_poly : Poly gStart := by
  unfold gStart; exact add_c (pLen_c Poly.identity) (pLen_c dropPL_poly)
theorem sgOf_poly : Poly sgOf := by
  unfold sgOf; exact seqPos_c gLen (gLen_c Poly.identity) Poly.identity gStart_poly (natVal_c dropPL_poly)
theorem dropSG_poly : Poly (fun w : List Bool => w.drop (sgOf w).1) :=
  drop_c Poly.identity (Poly.comp Poly.fst sgOf_poly)
theorem oStart_poly : Poly oStart := by
  unfold oStart; exact add_c (Poly.comp Poly.fst sgOf_poly) (pLen_c dropSG_poly)
theorem soOf_poly : Poly soOf := by
  unfold soOf; exact seqPos_c pLen (pLen_c Poly.identity) Poly.identity oStart_poly (natVal_c dropSG_poly)

theorem mapTok_poly : Poly (fun a : List Bool × List ℕ => a.2.map (fun p => gTok (a.1.drop p))) := by
  refine Poly.list_map (f := fun (a : List Bool × List ℕ) (p : ℕ) => gTok (a.1.drop p)) ?_ Poly.snd
  exact gTok_c (drop_c (Poly.comp Poly.fst Poly.fst) Poly.snd)

theorem mapNat_poly : Poly (fun a : List Bool × List ℕ => a.2.map (fun p => natVal (a.1.drop p))) := by
  refine Poly.list_map (f := fun (a : List Bool × List ℕ) (p : ℕ) => natVal (a.1.drop p)) ?_ Poly.snd
  exact natVal_c (drop_c (Poly.comp Poly.fst Poly.fst) Poly.snd)

attribute [irreducible] gStart sgOf oStart soOf

set_option maxHeartbeats 1000000 in
theorem mapG_poly : Poly (fun w : List Bool => (sgOf w).2.map (fun p => gTok (w.drop p))) :=
  Poly.comp (f := fun a : List Bool × List ℕ => a.2.map (fun p => gTok (a.1.drop p)))
    (g := fun w => (w, (sgOf w).2)) mapTok_poly (Poly.pair Poly.identity (Poly.comp Poly.snd sgOf_poly))

set_option maxHeartbeats 1000000 in
theorem mapO_poly : Poly (fun w : List Bool => (soOf w).2.map (fun p => natVal (w.drop p))) :=
  Poly.comp (f := fun a : List Bool × List ℕ => a.2.map (fun p => natVal (a.1.drop p)))
    (g := fun w => (w, (soOf w).2)) mapNat_poly (Poly.pair Poly.identity (Poly.comp Poly.snd soOf_poly))

set_option maxHeartbeats 1000000 in
theorem parseC_poly : Poly parseC := by
  have e : parseC = (fun w : List Bool => ((natVal w, (sgOf w).2.map (fun p => gTok (w.drop p)),
      (soOf w).2.map (fun p => natVal (w.drop p))), (soOf w).1)) := funext parseC_eq
  rw [e]
  exact Poly.pair (Poly.pair (natVal_c Poly.identity) (Poly.pair mapG_poly mapO_poly)) (Poly.comp Poly.fst soOf_poly)


/-! ### Evaluating a parsed circuit -/

def gVal (ws : List Bool) (g : ℕ × ℕ × ℕ) : Bool :=
  if g.1 = 0 then decide (g.2.1 = 1)
  else if g.1 = 1 then !(ws[g.2.1]?.getD false)
  else if g.1 = 2 then (ws[g.2.1]?.getD false && ws[g.2.2]?.getD false)
  else (ws[g.2.1]?.getD false || ws[g.2.2]?.getD false)

def wires (gs : List (ℕ × ℕ × ℕ)) (x : List Bool) : List Bool := gs.foldl (fun ws g => ws ++ [gVal ws g]) x

def evalR (c : CR) (x : List Bool) : List Bool := c.2.2.map (fun o => (wires c.2.1 x)[o]?.getD false)

theorem gVal_rep (ws : List Bool) (g : Gate) : gVal ws (gRep g) = g.value ws := by
  cases g with
  | const b => cases b <;> simp [gVal, gRep, Gate.value]
  | not i => simp [gVal, gRep, Gate.value, List.getD_eq_getElem?_getD]
  | and i j => simp [gVal, gRep, Gate.value, List.getD_eq_getElem?_getD]
  | or i j => simp [gVal, gRep, Gate.value, List.getD_eq_getElem?_getD]

theorem evalR_rep (C : Circuit) (x : List Bool) : evalR (cRep C) x = C.eval x := by
  unfold evalR cRep wires Circuit.eval
  simp only [List.foldl_map, gVal_rep, List.getD_eq_getElem?_getD]

theorem len_le_enc {β : Type} [Coding β] (l : List β) : l.length ≤ (enc l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    show _ ≤ (encodeList enc (x :: l)).length
    rw [EncodedList.cons_length]; change _ ≤ _ + (enc l).length; simp; omega

theorem wires_len (gs : List (ℕ × ℕ × ℕ)) (x : List Bool) : (wires gs x).length = x.length + gs.length := by
  unfold wires
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, List.length_cons]; rw [ih]; simp; ring

theorem gVal_poly : Poly (fun p : List Bool × (ℕ × ℕ × ℕ) => gVal p.1 p.2) := by
  unfold gVal; fun_prop

theorem wires_poly : Poly (fun a : List (ℕ × ℕ × ℕ) × List Bool => wires a.1 a.2) := by
  unfold wires
  refine FptBridge.poly_foldl (op := fun (_ : List (ℕ × ℕ × ℕ) × List Bool) ws g => ws ++ [gVal ws g])
    ?_ Poly.fst Poly.snd (Polynomial.C 3 * Polynomial.X) ?_
  · have := gVal_poly
    refine app_c (Poly.comp Poly.fst Poly.snd) (cons_c ?_ (const_c []))
    exact Poly.comp (f := fun p : List Bool × (ℕ × ℕ × ℕ) => gVal p.1 p.2) (g := fun p : (List (ℕ × ℕ × ℕ) × List Bool) × (List Bool × (ℕ × ℕ × ℕ)) => p.2) this Poly.snd
  · intro a pre suf hps
    have h1 := wires_len pre a.2
    unfold wires at h1
    rw [enc_bool_list, h1]
    have hp : pre.length ≤ a.1.length := by rw [hps]; simp
    have h2 := len_le_enc a.1
    have h3 := enc_bool_list a.2
    have h4 := Pebble.enc_pair_len a
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

theorem evalR_poly : Poly (fun a : CR × List Bool => evalR a.1 a.2) := by
  unfold evalR
  have hw : Poly (fun a : CR × List Bool => wires a.1.2.1 a.2) :=
    Poly.comp (f := fun a : List (ℕ × ℕ × ℕ) × List Bool => wires a.1 a.2) wires_poly
      (Poly.pair (Poly.comp Poly.fst (Poly.comp Poly.snd Poly.fst)) Poly.snd)
  exact Poly.list_map (f := fun (a : CR × List Bool) (o : ℕ) => (wires a.1.2.1 a.2)[o]?.getD false)
    (Poly.list_getD_comp false (Poly.comp hw Poly.fst) Poly.snd) (by fun_prop)


/-! ### Parsing an RSVL instance -/

/-- A parsed RSVL instance: `m`, `S`, `V`, `L`, `v0`. -/
abbrev IR := ℕ × CR × CR × ℕ × List Bool


def q1 (w : List Bool) : ℕ := pLen w
def q2 (w : List Bool) : ℕ := q1 w + (parseC (w.drop (q1 w))).2
def q3 (w : List Bool) : ℕ := q2 w + (parseC (w.drop (q2 w))).2
def q4 (w : List Bool) : ℕ := q3 w + pLen (w.drop (q3 w))

def parseI (w : List Bool) : IR :=
  (natVal w, (parseC (w.drop (q1 w))).1, (parseC (w.drop (q2 w))).1, natVal (w.drop (q3 w)), pBits (w.drop (q4 w)))



attribute [irreducible] q1 q2 q3 q4


end PPADSIS.SubexpSIS.Parse

end

/-! ## Solutions.GC_rtc -/
section

/-! # Locating a regular tree circuit and a time inside a soundness adversary's output -/

namespace PPADSIS.SubexpSIS.Parse
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile

/-- Length of the circuit description at the front of `w`. -/
def cLen (w : List Bool) : ℕ := (parseC w).2

theorem cLen_enc (C : Circuit) (r : List Bool) : cLen (C.enc ++ r) = C.enc.length := by
  unfold cLen; rw [parseC_enc]

theorem cLen_poly : Poly cLen := by
  unfold cLen; exact Poly.comp (f := fun x : CR × ℕ => x.2) (g := parseC) Poly.snd parseC_poly


theorem circ_enc_ne (C : Circuit) : C.enc ≠ [] := by
  unfold Circuit.enc; simp [encNat]


def rP2 (w : List Bool) : ℕ := pLen w + cLen (w.drop (pLen w))
def rP3 (w : List Bool) : ℕ := rP2 w + pLen (w.drop (rP2 w))


theorem rP2_poly : Poly rP2 := by
  unfold rP2
  have h1 : Poly (fun w : List Bool => pLen w) := pLen_c Poly.identity
  exact add_c h1 (Poly.comp cLen_poly (drop_c Poly.identity h1))
theorem rP3_poly : Poly rP3 := by
  unfold rP3; exact add_c rP2_poly (pLen_c (drop_c Poly.identity rP2_poly))

attribute [local irreducible] cLen rP2 rP3





end PPADSIS.SubexpSIS.Parse

end

/-! ## Solutions.U6_rep -/
section

/-! # Corollary 6.16, part 30: parsing regular tree circuits and compiling them on representations -/

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Parse

/-- A parsed regular tree circuit. -/
abbrev RR := ℕ × CR × List CR

def rRep (C : RTC) : RR := (C.p, cRep C.leaf, C.comb.map cRep)

def parseR (w : List Bool) : RR :=
  (natVal w, (parseC (w.drop (pLen w))).1,
    (seqPos cLen w (rP3 w) (natVal (w.drop (rP2 w)))).2.map (fun p => (parseC (w.drop p)).1))

theorem parseR_enc (C : RTC) (r : List Bool) : parseR (C.enc ++ r) = rRep C := by
  set cs := C.comb.map Circuit.enc
  have hcs : C.comb.flatMap Circuit.enc = cs.flatten := by simp [cs, List.flatMap]
  have hw : C.enc ++ r = (encNat C.p ++ C.leaf.enc ++ encNat C.comb.length) ++ cs.flatten ++ r := by
    simp [RTC.enc, hcs]
  have hS := seqPos_spec cLen (fun w => (parseC w).1) cs
    (by intro t ht r'; simp only [cs, List.mem_map] at ht; obtain ⟨c, -, rfl⟩ := ht
        exact ⟨by rw [parseC_enc, ← List.append_nil c.enc, parseC_enc], cLen_enc c r'⟩)
    (by intro t ht; simp only [cs, List.mem_map] at ht; obtain ⟨c, -, rfl⟩ := ht; exact circ_enc_ne c)
    (encNat C.p ++ C.leaf.enc ++ encNat C.comb.length) r
  simp only at hS
  rw [← hw] at hS
  have hl : cs.length = C.comb.length := by simp [cs]
  rw [hl] at hS
  have d1 : pLen (C.enc ++ r) = (encNat C.p).length := by
    rw [show C.enc ++ r = encNat C.p ++ (C.leaf.enc ++ (encNat C.comb.length ++ (cs.flatten ++ r))) by
      rw [hw]; simp, pLen_enc]
  have d2 : (C.enc ++ r).drop (encNat C.p).length = C.leaf.enc ++ (encNat C.comb.length ++ (cs.flatten ++ r)) := by
    rw [hw]; simp
  have d3 : (C.enc ++ r).drop ((encNat C.p).length + C.leaf.enc.length) = encNat C.comb.length ++ (cs.flatten ++ r) := by
    rw [hw]; simp [← List.drop_drop]
  have e2 : rP2 (C.enc ++ r) = (encNat C.p).length + C.leaf.enc.length := by
    unfold rP2; rw [d1, d2, cLen_enc]
  have e3 : rP3 (C.enc ++ r) = (encNat C.p ++ C.leaf.enc ++ encNat C.comb.length).length := by
    unfold rP3; rw [e2, d3, pLen_enc]; simp only [List.length_append]
  unfold parseR rRep
  rw [d1, d2, parseC_enc, e3, e2, d3, natVal_enc', hS.2]
  have hp : natVal (C.enc ++ r) = C.p := by
    rw [show C.enc ++ r = encNat C.p ++ (C.leaf.enc ++ (encNat C.comb.length ++ (cs.flatten ++ r))) by rw [hw]; simp,
      natVal_enc']
  rw [hp]; simp [cs, List.map_map, Function.comp_def]
  intro a _
  have := parseC_enc a []
  rw [List.append_nil] at this
  rw [this]

theorem parseR_poly : Poly parseR := by
  unfold parseR
  refine Poly.pair (natVal_c Poly.identity) (Poly.pair
    (Poly.comp Poly.fst (Poly.comp parseC_poly (drop_c Poly.identity (pLen_c Poly.identity)))) ?_)
  exact Poly.list_map (f := fun (w : List Bool) (p : ℕ) => (parseC (w.drop p)).1)
    (Poly.comp Poly.fst (Poly.comp parseC_poly (drop_c Poly.fst Poly.snd)))
    (Poly.comp Poly.snd (seqPos_c cLen cLen_poly Poly.identity rP3_poly (natVal_c (drop_c Poly.identity rP2_poly))))

/-! ### Compiling on representations -/

def gateTermsR (w : ℕ) (tr : ℕ × ℕ × ℕ) : List Term :=
  if tr.1 = 0 then (if tr.2.1 = 1 then [(0, 0, w, 1)] else [])
  else if tr.1 = 1 then [(0, 0, w, 1), (0, 1 + tr.2.1, w, -1)]
  else if tr.1 = 2 then [(1 + tr.2.1, 1 + tr.2.2, w, 1)]
  else [(0, 1 + tr.2.1, w, 1), (0, 1 + tr.2.2, w, 1), (1 + tr.2.1, 1 + tr.2.2, w, -1)]

theorem gateTermsR_eq (w : ℕ) (g : Gate) : gateTermsR w (gRep g) = gateTerms w g := by
  cases g with
  | const b => cases b <;> simp [gateTermsR, gRep, gateTerms]
  | not i => simp [gateTermsR, gRep, gateTerms]
  | and i j => simp [gateTermsR, gRep, gateTerms]
  | or i j => simp [gateTermsR, gRep, gateTerms]

/-- Gate layer with the copy range clamped by `Lw`. -/
def gateLayerR (Lw n : ℕ) (tr : ℕ × ℕ × ℕ) : List Term := copyTerms (min (n + 1) Lw) ++ gateTermsR (n + 1) tr

def gateLayersR (Lw n : ℕ) (gs : List (ℕ × ℕ × ℕ)) : List (List Term) :=
  (List.range gs.length).map (fun k => gateLayerR Lw (n + k) (gs.getD k (0, 0, 0)))

def circLayersR (Lw : ℕ) (cr : CR) : List (List Term) := gateLayersR Lw cr.1 cr.2.1 ++ [outLayer cr.2.2]

def widthR (rr : RR) (h : ℕ) : ℕ := if h = 0 then rr.2.1.2.2.length else (rr.2.2.getD (h - 1) (0, [], [])).2.2.length

def levR (L : ℕ) (rr : RR) (k : ℕ) : List Step :=
  if k = 0 then (circLayersR L rr.2.1).map (fun l => (0, l))
  else (1, firstLayer L (widthR rr (k - 1))) :: (circLayersR L (rr.2.2.getD (k - 1) (0, [], []))).map (fun l => (0, l))

def levsMR (L : ℕ) (rr : RR) (h : ℕ) : List (Step × ℕ) :=
  (List.range (h + 1)).flatMap (fun k => (levR L rr k).map (fun s => (s, h - k)))

theorem cRep_empty : cRep Circuit.empty = (0, [], []) := rfl

theorem combAt_rep (C : RTC) (h : ℕ) : (C.comb.map cRep).getD (h - 1) (0, [], []) = cRep (C.combAt h) := by
  simp only [RTC.combAt, ← cRep_empty, List.getD_map]

theorem circLayersR_eq (Lw : ℕ) (D : Circuit) (hD : D.WF) (hL : D.nIn + D.gates.length + 1 ≤ Lw) :
    circLayersR Lw (cRep D) = circLayers D := by
  unfold circLayersR circLayers cRep gateLayersR gateLayers
  congr 1
  refine List.ext_getElem (by simp) (fun k h1 h2 => ?_)
  simp only [List.getElem_map, List.getElem_range, List.getElem_mapIdx, List.length_map] at h1 ⊢
  have hk : k < D.gates.length := by simpa using h1
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, gateLayerR, gateLayer, gateTermsR_eq,
    min_eq_left (by omega)]

theorem widthR_eq (C : RTC) (h : ℕ) : widthR (rRep C) h = C.width h := by
  unfold widthR RTC.width rRep
  split_ifs
  · simp [cRep]
  · rw [combAt_rep]; simp [cRep]

theorem levR_eq (d : ℕ) (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (k : ℕ) (hk : k ≤ C.p) :
    levR (L0 d) (rRep C) k = lev d C k := by
  unfold levR lev
  split_ifs with h0
  · have hls : C.leaf.size ≤ C.size := by simp [RTC.size]
    simp only [Circuit.size] at hls
    simp only [rRep]
    rw [circLayersR_eq _ _ hC.2.1 (by omega)]
  · have hcs := combAt_size C hC k (by omega) hk
    simp only [rRep]
    rw [combAt_rep, circLayersR_eq _ _ (hC.2.2.2 k (by omega) hk).1 (by simp only [Circuit.size] at hcs; omega),
      show widthR (C.p, cRep C.leaf, C.comb.map cRep) (k - 1) = C.width (k - 1) from widthR_eq C (k - 1)]

theorem levsMR_eq (d : ℕ) (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (h : ℕ) (hh : h ≤ C.p) :
    levsMR (L0 d) (rRep C) h = levsM d C h := by
  unfold levsMR levsM
  refine List.flatMap_congr (fun k hk => ?_)
  rw [levR_eq d C hC hL k (by rw [List.mem_range] at hk; omega)]

/-! ### Polynomial time of the compiler -/

section
variable {α : Type} [Coding α]

theorem poly_copyTerms {k : α → ℕ} (hk : Poly k) {Lu : α → List Unit} (hLu : Poly Lu) (hb : ∀ z, k z ≤ (Lu z).length) :
    Poly (fun z => copyTerms (k z)) := by
  unfold copyTerms
  exact Poly.list_map (f := fun (_ : α) (c : ℕ) => ((0, c, c, 1) : Term))
    (Poly.pair (const_c 0) (Poly.pair Poly.snd (Poly.pair Poly.snd (const_c 1)))) (range_bd_c hk hLu hb)

theorem poly_gateTermsR {w : α → ℕ} (hw : Poly w) {tr : α → ℕ × ℕ × ℕ} (htr : Poly tr) :
    Poly (fun z => gateTermsR (w z) (tr z)) := by
  unfold gateTermsR
  have h1 : Poly (fun z => (tr z).1) := Poly.comp Poly.fst htr
  have h2 : Poly (fun z => (tr z).2.1) := Poly.comp Poly.fst (Poly.comp Poly.snd htr)
  have h3 : Poly (fun z => (tr z).2.2) := Poly.comp Poly.snd (Poly.comp Poly.snd htr)
  have t : ∀ {a b c : α → ℕ} {e : α → ℤ}, Poly a → Poly b → Poly c → Poly e → Poly (fun z => ((a z, b z, c z, e z) : Term)) :=
    fun ha hb hc he => Poly.pair ha (Poly.pair hb (Poly.pair hc he))
  refine Poly.ite_prop (Poly.nat_eq_comp h1 (const_c 0))
    (Poly.ite_prop (Poly.nat_eq_comp h2 (const_c 1)) (cons_c (t (const_c 0) (const_c 0) hw (const_c 1)) nil_c) nil_c)
    (Poly.ite_prop (Poly.nat_eq_comp h1 (const_c 1))
      (cons_c (t (const_c 0) (const_c 0) hw (const_c 1)) (cons_c (t (const_c 0) (add_c (const_c 1) h2) hw (const_c (-1))) nil_c))
      (Poly.ite_prop (Poly.nat_eq_comp h1 (const_c 2)) (cons_c (t (add_c (const_c 1) h2) (add_c (const_c 1) h3) hw (const_c 1)) nil_c)
        (cons_c (t (const_c 0) (add_c (const_c 1) h2) hw (const_c 1)) (cons_c (t (const_c 0) (add_c (const_c 1) h3) hw (const_c 1))
          (cons_c (t (add_c (const_c 1) h2) (add_c (const_c 1) h3) hw (const_c (-1))) nil_c)))))

theorem poly_circLayersR {Lu : α → List Unit} (hLu : Poly Lu) {cr : α → CR} (hcr : Poly cr) :
    Poly (fun z => circLayersR (Lu z).length (cr z)) := by
  unfold circLayersR gateLayersR gateLayerR outLayer
  refine app_c ?_ (cons_c ?_ nil_c)
  · refine Poly.list_map (f := fun z k => copyTerms (min ((cr z).1 + k + 1) (Lu z).length) ++
        gateTermsR ((cr z).1 + k + 1) ((cr z).2.1.getD k (0, 0, 0))) ?_ (range_c (Poly.comp Poly.fst (Poly.comp Poly.snd hcr)))
    have hn : Poly (fun y : α × ℕ => (cr y.1).1 + y.2 + 1) :=
      add_c (add_c (Poly.comp Poly.fst (Poly.comp hcr Poly.fst)) Poly.snd) (const_c 1)
    refine app_c (poly_copyTerms (min_c hn (len_c (Poly.comp hLu Poly.fst))) (Poly.comp hLu Poly.fst) (fun y => min_le_right _ _))
      (poly_gateTermsR hn ?_)
    have : (fun y : α × ℕ => (cr y.1).2.1.getD y.2 (0, 0, 0)) = fun y => (cr y.1).2.1[y.2]?.getD (0, 0, 0) := by
      funext y; rw [List.getD_eq_getElem?_getD]
    rw [this]; exact Poly.list_getD_comp _ (Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp hcr Poly.fst))) Poly.snd
  · refine cons_c (const_c _) (Poly.list_map (f := fun z t => ((0, 1 + (cr z).2.2.getD t 0, 1 + t, 1) : Term)) ?_
      (range_c (Poly.comp Poly.snd (Poly.comp Poly.snd hcr))))
    have hg : Poly (fun y : α × ℕ => (cr y.1).2.2.getD y.2 0) := by
      have : (fun y : α × ℕ => (cr y.1).2.2.getD y.2 0) = fun y => (cr y.1).2.2[y.2]?.getD 0 := by
        funext y; rw [List.getD_eq_getElem?_getD]
      rw [this]; exact Poly.list_getD_comp _ (Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp hcr Poly.fst))) Poly.snd
    exact Poly.pair (const_c 0) (Poly.pair (add_c (const_c 1) hg) (Poly.pair (add_c (const_c 1) Poly.snd) (const_c 1)))

theorem poly_crAt {rr : α → RR} (hrr : Poly rr) {k : α → ℕ} (hk : Poly k) :
    Poly (fun z => (rr z).2.2.getD (k z) (0, [], [])) := by
  have : (fun z => (rr z).2.2.getD (k z) (0, [], [])) = fun z => (rr z).2.2[k z]?.getD (0, [], []) := by
    funext z; rw [List.getD_eq_getElem?_getD]
  rw [this]; exact Poly.list_getD_comp _ (Poly.comp Poly.snd (Poly.comp Poly.snd hrr)) hk

theorem poly_widthR {rr : α → RR} (hrr : Poly rr) {h : α → ℕ} (hh : Poly h) : Poly (fun z => widthR (rr z) (h z)) := by
  unfold widthR
  exact Poly.ite_prop (Poly.nat_eq_comp hh (const_c 0)) (len_c (Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.fst (Poly.comp Poly.snd hrr)))))
    (len_c (Poly.comp Poly.snd (Poly.comp Poly.snd (poly_crAt hrr (sub_c hh (const_c 1))))))

theorem poly_firstLayer {Lv : α → ℕ} (hLv : Poly Lv) {rr : α → RR} (hrr : Poly rr) {h : α → ℕ} (hh : Poly h) :
    Poly (fun z => firstLayer (Lv z) (widthR (rr z) (h z))) := by
  unfold firstLayer
  have hw := poly_widthR hrr hh
  -- the witness for `range v`: the corresponding output list
  have hwit : Poly (fun z => if h z = 0 then (rr z).2.1.2.2 else ((rr z).2.2.getD (h z - 1) (0, [], [])).2.2) :=
    Poly.ite_prop (Poly.nat_eq_comp hh (const_c 0)) (Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.fst (Poly.comp Poly.snd hrr))))
      (Poly.comp Poly.snd (Poly.comp Poly.snd (poly_crAt hrr (sub_c hh (const_c 1)))))
  have hb : ∀ z, widthR (rr z) (h z) ≤ (if h z = 0 then (rr z).2.1.2.2 else ((rr z).2.2.getD (h z - 1) (0, [], [])).2.2).length := by
    intro z; unfold widthR; split_ifs <;> rfl
  have hr := range_bd_c hw hwit hb
  refine cons_c (const_c _) (app_c ?_ ?_)
  · exact Poly.list_map (f := fun (_ : α) (t : ℕ) => ((0, 1 + t, 1 + t, 1) : Term))
      (Poly.pair (const_c 0) (Poly.pair (add_c (const_c 1) Poly.snd) (Poly.pair (add_c (const_c 1) Poly.snd) (const_c 1)))) hr
  · exact Poly.list_map (f := fun z t => ((Lv z, Lv z + (1 + t), 1 + widthR (rr z) (h z) + t, 1) : Term))
      (Poly.pair (Poly.comp hLv Poly.fst) (Poly.pair (add_c (Poly.comp hLv Poly.fst) (add_c (const_c 1) Poly.snd))
        (Poly.pair (add_c (add_c (const_c 1) (Poly.comp hw Poly.fst)) Poly.snd) (const_c 1)))) hr

theorem poly_levR {Lu : α → List Unit} (hLu : Poly Lu) {rr : α → RR} (hrr : Poly rr) {k : α → ℕ} (hk : Poly k) :
    Poly (fun z => levR (Lu z).length (rr z) (k z)) := by
  unfold levR
  have hm : ∀ {cr : α → CR}, Poly cr → Poly (fun z => (circLayersR (Lu z).length (cr z)).map (fun l => ((0 : ℕ), l))) :=
    fun hcr => Poly.list_map (f := fun (_ : α) (l : List Term) => ((0 : ℕ), l)) (Poly.pair (const_c 0) Poly.snd)
      (poly_circLayersR hLu hcr)
  exact Poly.ite_prop (Poly.nat_eq_comp hk (const_c 0)) (hm (Poly.comp Poly.fst (Poly.comp Poly.snd hrr)))
    (cons_c (Poly.pair (const_c 1) (poly_firstLayer (len_c hLu) hrr (sub_c hk (const_c 1))))
      (hm (poly_crAt hrr (sub_c hk (const_c 1)))))

/-- The steps of the node at height `h`, with `h` clamped by the unary length `|Lu|`. -/
theorem poly_levsMR [Inhabited α] {Lu : α → List Unit} (hLu : Poly Lu) {rr : α → RR} (hrr : Poly rr) {h : α → ℕ} (hh : Poly h) :
    Poly (fun z => levsMR (Lu z).length (rr z) (min (h z) (Lu z).length)) := by
  unfold levsMR
  have hm : Poly (fun z => min (h z) (Lu z).length) := min_c hh (len_c hLu)
  exact Poly.list_flatMap (f := fun z k => (levR (Lu z).length (rr z) k).map (fun s => (s, min (h z) (Lu z).length - k)))
    (Poly.list_map (f := fun (y : α × ℕ) (s : Step) => (s, min (h y.1) (Lu y.1).length - y.2))
      (Poly.pair Poly.snd (sub_c (Poly.comp hm (Poly.comp Poly.fst Poly.fst)) (Poly.comp Poly.snd Poly.fst)))
      (poly_levR (Poly.comp hLu Poly.fst) (Poly.comp hrr Poly.fst) Poly.snd))
    (range_bd_c (add_c hm (const_c 1)) (Poly.list_map (f := fun (_ : α) (_ : Unit) => ()) (const_c ()) (cons_c (const_c ()) hLu))
      (fun z => by simp))

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.C3_vertex -/
section

/-! # Bit encoding of line vertices -/

namespace PPADSIS.SubexpSIS.Parse
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble

/-! ### Big-endian bits -/

theorem valBE_cons (b : Bool) (l : List Bool) : valBE (b :: l) = (if b then 1 else 0) * 2 ^ l.length + valBE l := by
  have key : ∀ (l : List Bool) (c : ℕ), l.foldl (fun acc b => 2 * acc + if b then 1 else 0) c =
      c * 2 ^ l.length + l.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 := by
    intro l; induction l with
    | nil => intro c; simp
    | cons x l ih => intro c; simp only [List.foldl_cons]; rw [ih, ih (2 * 0 + _)]; split_ifs <;> simp [pow_succ] <;> ring
  unfold valBE; simp only [List.foldl_cons]; rw [key]; simp

theorem valBE_bitsBE : ∀ (w a : ℕ), valBE (bitsBE w a) = a % 2 ^ w
  | 0, a => by simp [bitsBE, valBE, Nat.mod_one]
  | w + 1, a => by
    rw [bitsBE, valBE_cons, valBE_bitsBE w a, length_bitsBE, Nat.pow_succ, Nat.mod_mul]
    have : a / 2 ^ w % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases h : a / 2 ^ w % 2 = 1
    · simp [h]; ring
    · have h0 : a / 2 ^ w % 2 = 0 := by omega
      simp [h, h0]
where length_bitsBE : ∀ w a, (bitsBE w a).length = w
  | 0, _ => rfl
  | w + 1, a => by simp [bitsBE, length_bitsBE w a]

theorem bitsBE_len (w a : ℕ) : (bitsBE w a).length = w := valBE_bitsBE.length_bitsBE w a

theorem bitsBE_eq : ∀ (w a : ℕ), bitsBE w a = (List.range w).reverse.map (fun t => (Nat.bits a)[t]?.getD false)
  | 0, a => rfl
  | w + 1, a => by
    rw [bitsBE, bitsBE_eq w a, List.range_succ, List.reverse_append, List.map_append]
    simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.singleton_append]
    congr 1
    rw [← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]; rfl

/-! ### The layout -/

def wC (n : ℕ) : ℕ := 2 * n + 2
def wS (n : ℕ) : ℕ := 2 * n + 1
def nS (n : ℕ) : ℕ := 2 * n + 3
/-- Length of a vertex code. -/
def vLen (n : ℕ) : ℕ := wC n + nS n * wS n

abbrev V := Vtx (List Bool)

def slotEnc (n : ℕ) (y : V) (j : ℕ) : List Bool :=
  if j < y.2.length then true :: ((y.2.getD j ([], 0)).1 ++ bitsBE n (y.2.getD j ([], 0)).2)
  else List.replicate (wS n) false

def encV (n : ℕ) (y : V) : List Bool := bitsBE (wC n) y.1 ++ (List.range (nS n)).flatMap (slotEnc n y)

def slotAt (n : ℕ) (z : List Bool) (j : ℕ) : List Bool := (z.drop (wC n + j * wS n)).take (wS n)

def decV (n : ℕ) (z : List Bool) : V :=
  (valBE (z.take (wC n)),
    ((List.range (nS n)).filter (fun j => (slotAt n z j).head?.getD false)).map
      (fun j => ((slotAt n z j).tail.take n, valBE ((slotAt n z j).tail.drop n))))




theorem block_get {β : Type} (B : ℕ) : ∀ (bs : List (List β)), (∀ b ∈ bs, b.length = B) →
    ∀ j (hj : j < bs.length), (bs.flatten.drop (j * B)).take B = bs[j]
  | [], _, j, hj => by simp at hj
  | b :: bs, hb, j, hj => by
    have hb0 := hb b (by simp)
    cases j with
    | zero => simp [← hb0]
    | succ j =>
      have ih := block_get B bs (fun b' h' => hb b' (by simp [h'])) j (by simpa using hj)
      rw [List.flatten_cons, show (j + 1) * B = b.length + j * B by rw [hb0]; ring, ← List.drop_drop,
        List.drop_left]
      simpa using ih






/-! ### Polynomial time of the vertex code (the width parameter is the length of a list) -/

theorem valBE_eq (l : List Bool) : valBE l = Word.value l.reverse := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    unfold valBE at *; rw [List.foldl_append, ih]; simp [Word.value_append]; cases b <;> simp; ring

theorem valBE_poly : Poly valBE := by
  rw [show valBE = fun l => Word.value l.reverse from funext valBE_eq]
  exact Poly.comp ⟨BooleanLists.valueProgram⟩ QMCNumericRuntime.parser_reverse_poly

section VP
variable {α : Type} [Coding α]

@[fun_prop] theorem valBE_c {l : α → List Bool} (hl : Poly l) : Poly (fun x => valBE (l x)) := Poly.comp valBE_poly hl

/-- A unary list of length `c₁ |u| + c₀`. -/
def uLin (c1 c0 : ℕ) (u : List Bool) : List Unit :=
  ((List.replicate c1 ()).flatMap (fun _ => u.map (fun _ => ()))) ++ List.replicate c0 ()

theorem uLin_len (c1 c0 : ℕ) (u : List Bool) : (uLin c1 c0 u).length = c1 * u.length + c0 := by
  simp [uLin, List.length_flatMap, List.sum_replicate]

theorem uLin_c (c1 c0 : ℕ) {u : α → List Bool} (hu : Poly u) : Poly (fun x => uLin c1 c0 (u x)) := by
  unfold uLin
  refine app_c ?_ (const_c _)
  refine Poly.list_flatMap (f := fun x (_ : Unit) => (u x).map (fun _ => ())) ?_ (const_c _)
  exact Poly.list_map (f := fun (_ : α × Unit) (_ : Bool) => ()) (const_c ()) (Poly.comp hu Poly.fst)

variable [Inhabited α]

/-- `List.range` of a linear function of a list length. -/
theorem rangeLin_c (c1 c0 : ℕ) {u : α → List Bool} (hu : Poly u) :
    Poly (fun x => List.range (c1 * (u x).length + c0)) := by
  have e : (fun x => List.range (c1 * (u x).length + c0)) = fun x => List.range (uLin c1 c0 (u x)).length := by
    funext x; rw [uLin_len]
  rw [e]; exact range_c (uLin_c c1 c0 hu)

theorem bitsBE_c (c1 c0 : ℕ) {u : α → List Bool} {a : α → ℕ} (hu : Poly u) (ha : Poly a) :
    Poly (fun x => bitsBE (c1 * (u x).length + c0) (a x)) := by
  have e : (fun x => bitsBE (c1 * (u x).length + c0) (a x)) =
      fun x => (List.range (c1 * (u x).length + c0)).reverse.map (fun t => (Nat.bits (a x))[t]?.getD false) := by
    funext x; rw [bitsBE_eq]
  rw [e]
  refine Poly.list_map (f := fun x (t : ℕ) => (Nat.bits (a x))[t]?.getD false) ?_
    (Poly.comp QMCNumericRuntime.parser_reverse_poly (rangeLin_c c1 c0 hu))
  exact Poly.list_getD_comp false (Poly.comp bits_poly (Poly.comp ha Poly.fst)) Poly.snd

theorem bitsBE1_c {u : α → List Bool} {a : α → ℕ} (hu : Poly u) (ha : Poly a) :
    Poly (fun x => bitsBE (u x).length (a x)) := by simpa using bitsBE_c 1 0 hu ha





end VP
end PPADSIS.SubexpSIS.Parse

end

/-! ## Solutions.U6_codec -/
section

/-! # Corollary 6.16, part 31: flat entry lists of stored proofs -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS

section
variable (d : ℕ)

/-- Rows of the tables of a step at input height `g`. -/
def rowsG (g : ℕ) : ℕ := (g + 1) * lB d

def nT (g : ℕ) : ℕ := d * d * d * d * rowsG d g * d
def nLc (g : ℕ) : ℕ := d * d * rowsG d g * d
def stepSz (g : ℕ) : ℕ := nT d g + nLc d g

/-- The flat entries of a stored layer proof at input height `g`. -/
def stepEnts (g : ℕ) (π : LPf) : List ℤ :=
  (List.range (nT d g)).map (fun k => π.T (k / d / rowsG d g / d / d) (k / d / rowsG d g / d % d)
      (k / d / rowsG d g % d) (k / d % rowsG d g) (k % d)) ++
  (List.range (nLc d g)).map (fun k => π.L (k / d / rowsG d g) (k / d % rowsG d g) (k % d))

/-- The stored layer proof read from flat entries. -/
def stepOf (g : ℕ) (E : List ℤ) : LPf :=
  ⟨fun r μ ν i j => if r < d * d ∧ μ < d ∧ ν < d ∧ i < rowsG d g ∧ j < d then
      E.getD ((((r * d + μ) * d + ν) * rowsG d g + i) * d + j) 0 else 0,
   fun r i j => if r < d * d ∧ i < rowsG d g ∧ j < d then E.getD (nT d g + (r * rowsG d g + i) * d + j) 0 else 0⟩

end

section
variable {d : ℕ}

theorem stepEnts_len (g : ℕ) (π : LPf) : (stepEnts d g π).length = stepSz d g := by
  simp [stepEnts, stepSz]

theorem stepOf_ents (hd : 0 < d) (g : ℕ) (π : LPf) (hc : canonP d g π = π) : stepOf d g (stepEnts d g π) = π := by
  obtain ⟨T, L⟩ := π
  have hT : ∀ r μ ν i j, T r μ ν i j =
      if r < d * d ∧ μ < d ∧ ν < d ∧ i < rowsG d g ∧ j < d then T r μ ν i j else 0 := by
    intro r μ ν i j
    have := congrArg (fun π => LPf.T π r μ ν i j) hc
    simp only [canonP] at this
    unfold rowsG; exact this.symm
  have hL : ∀ r i j, L r i j = if r < d * d ∧ i < rowsG d g ∧ j < d then L r i j else 0 := by
    intro r i j
    have := congrArg (fun π => LPf.L π r i j) hc
    simp only [canonP] at this
    unfold rowsG; exact this.symm
  simp only [stepOf, LPf.mk.injEq]
  constructor
  · funext r μ ν i j
    conv_rhs => rw [hT r μ ν i j]
    split_ifs with h
    · obtain ⟨hr, hμ, hν, hi, hj⟩ := h
      have hk : (((r * d + μ) * d + ν) * rowsG d g + i) * d + j < nT d g := by
        unfold nT; exact enc_lt (enc_lt (enc_lt (enc_lt (by simpa [mul_comm, mul_assoc] using hr) hμ) hν) hi) hj
      rw [stepEnts, List.getD_append _ _ _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk),
        List.getElem_map, List.getElem_range]
      simp only [idx_div hj, idx_mod hj, idx_div hi, idx_mod hi, idx_div hν, idx_mod hν, idx_div hμ, idx_mod hμ]
    · rfl
  · funext r i j
    conv_rhs => rw [hL r i j]
    split_ifs with h
    · obtain ⟨hr, hi, hj⟩ := h
      have hk : (r * rowsG d g + i) * d + j < nLc d g := by unfold nLc; exact enc_lt (enc_lt hr hi) hj
      have hl1 : ((List.range (nT d g)).map (fun k => T (k / d / rowsG d g / d / d) (k / d / rowsG d g / d % d)
          (k / d / rowsG d g % d) (k / d % rowsG d g) (k % d))).length = nT d g := by simp
      rw [stepEnts, show nT d g + (r * rowsG d g + i) * d + j = nT d g + ((r * rowsG d g + i) * d + j) by ring,
        List.getD_append_right _ _ _ _ (by rw [hl1]; omega), hl1, Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
      simp only [idx_div hj, idx_mod hj, idx_div hi, idx_mod hi]
    · rfl

/-! ### Node proofs as entry lists -/

def nodeEnts (d' : ℕ) (ss : List (Step × ℕ)) (πs : List LPf) : List ℤ :=
  (List.zipWith (fun sm π => stepEnts d' (sm.1.1 + sm.2) π) ss πs).flatten

def nodeOf (d' : ℕ) : List (Step × ℕ) → List ℤ → List LPf
  | [], _ => []
  | sm :: ss, E => stepOf d' (sm.1.1 + sm.2) (E.take (stepSz d' (sm.1.1 + sm.2))) ::
      nodeOf d' ss (E.drop (stepSz d' (sm.1.1 + sm.2)))

def nodeSz (d' : ℕ) (ss : List (Step × ℕ)) : ℕ := (ss.map (fun sm => stepSz d' (sm.1.1 + sm.2))).sum

theorem nodeOf_ents (hd : 0 < d) : ∀ (ss : List (Step × ℕ)) (πs : List LPf), Canon d ss πs →
    nodeOf d ss (nodeEnts d ss πs) = πs
  | [], [], _ => rfl
  | sm :: ss, π :: πs, h => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.1 h
    simp only [nodeEnts, List.zipWith_cons_cons, List.flatten_cons, nodeOf]
    have hl := stepEnts_len (d := d) (sm.1.1 + sm.2) π
    rw [List.take_left' hl, List.drop_left' hl, stepOf_ents hd _ _ h1]
    exact congrArg _ (nodeOf_ents hd ss πs h2)
  | [], _ :: _, h => by simp [Canon] at h
  | _ :: _, [], h => by simp [Canon] at h

theorem nodeEnts_len : ∀ (ss : List (Step × ℕ)) (πs : List LPf), Canon d ss πs →
    (nodeEnts d ss πs).length = nodeSz d ss
  | [], [], _ => rfl
  | sm :: ss, π :: πs, h => by
    obtain ⟨_, h2⟩ := List.forall₂_cons.1 h
    simp only [nodeEnts, List.zipWith_cons_cons, List.flatten_cons, List.length_append, stepEnts_len, nodeSz,
      List.map_cons, List.sum_cons] at *
    have := nodeEnts_len ss πs h2
    simp only [nodeEnts, nodeSz] at this
    rw [this]
  | [], _ :: _, h => by simp [Canon] at h
  | _ :: _, [], h => by simp [Canon] at h

/-! ### Integers as `w`-bit words (offset binary) -/

def encI (w : ℕ) (v : ℤ) : List Bool := bitsBE w (v + 2 ^ (w - 1)).toNat
def decI (w : ℕ) (l : List Bool) : ℤ := (valBE l : ℤ) - 2 ^ (w - 1)

theorem bitsBE_add' : ∀ (n a c : ℕ), bitsBE n (a + c * 2 ^ n) = bitsBE n a
  | 0, _, _ => rfl
  | n + 1, a, c => by
    simp only [bitsBE]
    have h1 : (a + c * 2 ^ (n + 1)) / 2 ^ n = a / 2 ^ n + 2 * c := by
      rw [show c * 2 ^ (n + 1) = (2 * c) * 2 ^ n by ring, Nat.add_mul_div_right _ _ (by positivity)]
    have h2 : a + c * 2 ^ (n + 1) = a + (2 * c) * 2 ^ n := by ring
    rw [h1, h2, bitsBE_add' n a (2 * c)]
    congr 2
    rw [Nat.add_mul_mod_self_left]

theorem valBE_lt' (l : List Bool) : valBE l < 2 ^ l.length := by
  rw [Parse.valBE_eq, ← List.length_reverse]; exact OAI.MetricKMedian.Binary.Word.value_lt _

theorem bitsBE_valBE' : ∀ l : List Bool, bitsBE l.length (valBE l) = l
  | [] => rfl
  | b :: l => by
    rw [List.length_cons, Parse.valBE_cons]
    simp only [bitsBE]
    have hv := valBE_lt' l
    rw [show (if b then 1 else 0) * 2 ^ l.length + valBE l = valBE l + (if b then 1 else 0) * 2 ^ l.length by ring,
      bitsBE_add', bitsBE_valBE' l, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hv]
    cases b <;> simp

theorem decI_encI (w : ℕ) (hw : 1 ≤ w) (v : ℤ) (hv : |v| < 2 ^ (w - 1)) : decI w (encI w v) = v := by
  unfold decI encI
  have h1 : 0 ≤ v + 2 ^ (w - 1) := by have := neg_abs_le v; linarith
  have h2 : (v + 2 ^ (w - 1)).toNat < 2 ^ w := by
    have : v + 2 ^ (w - 1) < 2 ^ w := by
      have e : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by
        rw [← pow_succ']; congr 1; omega
      have := le_abs_self v; linarith
    have e2 : (((v + 2 ^ (w - 1)).toNat : ℕ) : ℤ) = v + 2 ^ (w - 1) := Int.toNat_of_nonneg h1
    have : (((v + 2 ^ (w - 1)).toNat : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by rw [e2]; push_cast; linarith
    exact_mod_cast this
  rw [Parse.valBE_bitsBE, Nat.mod_eq_of_lt h2, Int.toNat_of_nonneg h1]; ring

theorem encI_len (w : ℕ) (v : ℤ) : (encI w v).length = w := Parse.bitsBE_len _ _

theorem encI_decI (w : ℕ) (l : List Bool) (hl : l.length = w) : encI w (decI w l) = l := by
  unfold encI decI
  rw [show (↑(valBE l) - 2 ^ (w - 1) + 2 ^ (w - 1) : ℤ) = (valBE l : ℤ) by ring, Int.toNat_natCast, ← hl,
    bitsBE_valBE']

/-- Re-encoding the decoded step entries gives them back. -/
theorem stepEnts_of (hd : 0 < d) (g : ℕ) (E : List ℤ) (hE : E.length = stepSz d g) : stepEnts d g (stepOf d g E) = E := by
  have hR : 0 < rowsG d g := by unfold rowsG; rw [lB_eq]; have := L0_pos hd; have := mC_pos hd; positivity
  refine List.ext_getElem? (fun k => ?_)
  unfold stepEnts
  by_cases hk : k < nT d g
  · rw [List.getElem?_append_left (by simpa using hk), List.getElem?_map, List.getElem?_range hk]
    simp only [Option.map_some, stepOf]
    have b1 : k / d < d * d * d * d * rowsG d g := Nat.div_lt_of_lt_mul (by unfold nT at hk; rwa [mul_comm] at hk)
    have b2 : k / d / rowsG d g < d * d * d * d := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at b1)
    have b3 : k / d / rowsG d g / d < d * d * d := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at b2)
    have b4 : k / d / rowsG d g / d / d < d * d := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at b3)
    rw [if_pos ⟨b4, Nat.mod_lt _ hd, Nat.mod_lt _ hd, Nat.mod_lt _ hR, Nat.mod_lt _ hd⟩]
    rw [Nat.div_add_mod', Nat.div_add_mod', Nat.div_add_mod', Nat.div_add_mod',
      List.getD_eq_getElem _ _ (by unfold stepSz at hE; omega), List.getElem?_eq_getElem (by unfold stepSz at hE; omega)]
  · rw [List.getElem?_append_right (by simpa using hk), List.length_map, List.length_range]
    by_cases hk2 : k - nT d g < nLc d g
    · rw [List.getElem?_map, List.getElem?_range hk2]
      simp only [Option.map_some, stepOf]
      have b1 : (k - nT d g) / d < d * d * rowsG d g := Nat.div_lt_of_lt_mul (by unfold nLc at hk2; rwa [mul_comm] at hk2)
      have b2 : (k - nT d g) / d / rowsG d g < d * d := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at b1)
      rw [if_pos ⟨b2, Nat.mod_lt _ hR, Nat.mod_lt _ hd⟩, Nat.div_add_mod', add_assoc, Nat.div_add_mod',
        show nT d g + (k - nT d g) = k by omega, List.getD_eq_getElem _ _ (by unfold stepSz at hE; omega),
        List.getElem?_eq_getElem (by unfold stepSz at hE; omega)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by unfold stepSz at hE; omega)]

theorem nodeEnts_of (hd : 0 < d) : ∀ (ss : List (Step × ℕ)) (E : List ℤ), E.length = nodeSz d ss →
    nodeEnts d ss (nodeOf d ss E) = E
  | [], E, h => by simp [nodeSz] at h; simp [nodeEnts, nodeOf, h]
  | sm :: ss, E, h => by
    simp only [nodeSz, List.map_cons, List.sum_cons] at h
    simp only [nodeOf, nodeEnts, List.zipWith_cons_cons, List.flatten_cons]
    rw [stepEnts_of hd _ _ (by simp; omega)]
    have := nodeEnts_of hd ss (E.drop (stepSz d (sm.1.1 + sm.2))) (by simp [nodeSz]; omega)
    simp only [nodeEnts] at this
    rw [this, List.take_append_drop]

theorem nodeOf_canon (hd : 0 < d) : ∀ (ss : List (Step × ℕ)) (E : List ℤ), Canon d ss (nodeOf d ss E)
  | [], _ => List.Forall₂.nil
  | sm :: ss, E => by
    refine List.Forall₂.cons ?_ (nodeOf_canon hd ss _)
    simp only [canonP, stepOf, LPf.mk.injEq, rowsG]
    constructor
    · funext r μ ν i j; split_ifs <;> simp_all
    · funext r i j; split_ifs <;> simp_all

/-! ### Entry lists as bits -/

def entsBits (w : ℕ) (E : List ℤ) : List Bool := E.flatMap (encI w)
def bitsEnts (w n : ℕ) (B : List Bool) : List ℤ := (List.range n).map (fun k => decI w ((B.drop (k * w)).take w))

theorem entsBits_len (w : ℕ) (E : List ℤ) : (entsBits w E).length = E.length * w := by
  simp [entsBits, List.length_flatMap, encI_len]

theorem flat_block {β : Type} (w : ℕ) : ∀ (bs : List (List β)), (∀ b ∈ bs, b.length = w) → ∀ k < bs.length,
    ((bs.flatten.drop (k * w)).take w) = bs[k]!
  | [], _, k, hk => by simp at hk
  | b :: bs, hb, 0, _ => by
    simp only [zero_mul, List.drop_zero, List.flatten_cons]
    rw [List.take_left' (hb b (by simp))]; simp
  | b :: bs, hb, k + 1, hk => by
    simp only [List.flatten_cons]
    rw [show (k + 1) * w = b.length + k * w by rw [hb b (by simp)]; ring, ← List.drop_drop, List.drop_left]
    rw [flat_block w bs (fun b' hb' => hb b' (by simp [hb'])) k (by simpa using hk)]
    simp

theorem bitsEnts_ents (w : ℕ) (hw : 1 ≤ w) (E : List ℤ) (hE : ∀ v ∈ E, |v| < 2 ^ (w - 1)) :
    bitsEnts w E.length (entsBits w E) = E := by
  refine List.ext_getElem (by simp [bitsEnts]) (fun k h1 h2 => ?_)
  simp only [bitsEnts, List.getElem_map, List.getElem_range, entsBits, List.flatMap]
  rw [flat_block w (E.map (encI w)) (by simp [encI_len]) k (by simpa using h2)]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h2, Option.map_some,
    Option.getD_some]
  exact decI_encI w hw _ (hE _ (List.getElem_mem _))

theorem slices_flat (w : ℕ) : ∀ (n : ℕ) (B : List Bool), B.length = n * w →
    ((List.range n).map (fun k => (B.drop (k * w)).take w)).flatten = B
  | 0, B, h => by simp at h; simp [h]
  | n + 1, B, h => by
    rw [List.range_succ, List.map_append, List.flatten_append]
    have e1 : (List.range n).map (fun k => (B.drop (k * w)).take w) =
        (List.range n).map (fun k => ((B.take (n * w)).drop (k * w)).take w) := by
      refine List.map_congr_left (fun k hk => ?_)
      rw [List.mem_range] at hk
      rw [List.drop_take, List.take_take]
      congr 1
      have : k * w + w ≤ n * w := by nlinarith
      omega
    have hl : (B.take (n * w)).length = n * w := by simp; rw [h]; nlinarith
    rw [e1, slices_flat w n (B.take (n * w)) hl, List.map_singleton, List.flatten_singleton,
      List.take_of_length_le (show (List.drop (n * w) B).length ≤ w by rw [List.length_drop, h, Nat.add_mul, one_mul]; omega),
      List.take_append_drop]

theorem ents_bitsEnts (w n : ℕ) (B : List Bool) (hB : B.length = n * w) : entsBits w (bitsEnts w n B) = B := by
  unfold entsBits bitsEnts
  rw [List.flatMap_map]
  conv_rhs => rw [← slices_flat w n B hB]
  rw [List.flatMap_def]
  congr 1
  refine List.map_congr_left (fun k hk => ?_)
  rw [List.mem_range] at hk
  refine encI_decI w _ ?_
  simp only [List.length_take, List.length_drop, hB]
  have : k * w + w ≤ n * w := by nlinarith
  omega

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_state -/
section

/-! # Corollary 6.16, part 32: the state layout -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS

/-- Slicing a concatenation of blocks of known lengths. -/
theorem flat_slice {β : Type} : ∀ (bs : List (List β)) (i : ℕ), i < bs.length →
    (bs.flatten.drop (((List.range i).map (fun j => (bs.getD j []).length)).sum)).take (bs.getD i []).length = bs.getD i []
  | [], i, h => by simp at h
  | b :: bs, 0, _ => by simp
  | b :: bs, i + 1, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ, List.flatten_cons]
    rw [← List.drop_drop, List.drop_left]
    exact flat_slice bs i (by simpa using h)

section
variable (d w : ℕ) (C : RTC)

def wid (h : ℕ) : ℕ := C.width h
def slotLen (h : ℕ) : ℕ := 1 + C.width h + nodeSz d (levsM d C h) * w

def encSlot (h : ℕ) : Option NP → List Bool
  | some P => true :: (P.y ++ entsBits w (nodeEnts d (levsM d C h) P.πs))
  | none => false :: List.replicate (C.width h + nodeSz d (levsM d C h) * w) false

def decSlot (h : ℕ) (B : List Bool) : Option NP :=
  if B.headD false then
    some ⟨(B.drop 1).take (C.width h),
      nodeOf d (levsM d C h) (bitsEnts w (nodeSz d (levsM d C h)) (B.drop (1 + C.width h)))⟩
  else none

/-- The slots region of a state. -/
def body (S : List (Option NP)) : List Bool := ((List.range (C.p + 1)).map (fun h => encSlot d w C h (S.getD h none))).flatten

def offs (h : ℕ) : ℕ := C.p + 1 + ((List.range h).map (slotLen d w C)).sum

/-- **The state string** at time `t`, padded to length `ℓ`. -/
def encS (ℓ t : ℕ) (S : List (Option NP)) : List Bool :=
  let x := bitsBE (C.p + 1) t ++ body d w C S
  x ++ List.replicate (ℓ - x.length) false

def decT (st : List Bool) : ℕ := valBE (st.take (C.p + 1))

def decSlots (st : List Bool) : List (Option NP) :=
  (List.range (C.p + 1)).map (fun h => decSlot d w C h ((st.drop (offs d w C h)).take (slotLen d w C h)))

/-- A slot is well formed: absent slots are all zero. -/
def slotFmt (B : List Bool) : Bool := B.headD false || B.all (fun b => !b)

/-- **The format check** of a state string. -/
def fmtOK (ℓ : ℕ) (st : List Bool) : Bool :=
  decide (st.length = ℓ) && decide (offs d w C (C.p + 1) ≤ ℓ) &&
  (List.range (C.p + 1)).all (fun h => slotFmt ((st.drop (offs d w C h)).take (slotLen d w C h))) &&
  (st.drop (offs d w C (C.p + 1))).all (fun b => !b)

/-- The honest-size condition on a node proof in slot `h`. -/
def GoodNP (h : ℕ) (P : NP) : Prop :=
  P.y.length = C.width h ∧ Canon d (levsM d C h) P.πs ∧ ∀ v ∈ nodeEnts d (levsM d C h) P.πs, |v| < 2 ^ (w - 1)

end

section
variable {d w : ℕ} {C : RTC}

theorem encSlot_len (h : ℕ) (P : Option NP) (hP : ∀ Q, P = some Q → GoodNP d w C h Q) :
    (encSlot d w C h P).length = slotLen d w C h := by
  cases P with
  | none => simp [encSlot, slotLen]; ring
  | some Q =>
    obtain ⟨h1, h2, _⟩ := hP Q rfl
    simp [encSlot, slotLen, entsBits_len, nodeEnts_len _ _ h2, h1]; ring

theorem decSlot_enc (hd : 0 < d) (hw : 1 ≤ w) (h : ℕ) (P : Option NP) (hP : ∀ Q, P = some Q → GoodNP d w C h Q) :
    decSlot d w C h (encSlot d w C h P) = P := by
  cases P with
  | none => simp [encSlot, decSlot]
  | some Q =>
    obtain ⟨h1, h2, h3⟩ := hP Q rfl
    simp only [encSlot, decSlot, List.headD_cons, if_true, List.drop_succ_cons, List.drop_zero]
    rw [List.take_left' h1, show 1 + C.width h = (Q.y.length) + 1 by rw [h1]; ring,
      List.drop_succ_cons, List.drop_left, ← nodeEnts_len _ _ h2,
      bitsEnts_ents w hw _ h3, nodeOf_ents hd _ _ h2]

theorem encSlot_dec (hd : 0 < d) (h : ℕ) (B : List Bool) (hB : B.length = slotLen d w C h) (hf : slotFmt B = true) :
    encSlot d w C h (decSlot d w C h B) = B := by
  unfold decSlot
  rcases B with _ | ⟨b, B⟩
  · simp [slotLen] at hB; omega
  · simp only [List.headD_cons]
    cases b
    · simp only [Bool.false_eq_true, if_false, encSlot]
      simp only [slotFmt, List.headD_cons, Bool.false_or, List.all_cons, Bool.not_false, Bool.true_and,
        List.all_eq_true, Bool.not_eq_true'] at hf
      congr 1
      simp only [slotLen, List.length_cons] at hB
      exact (List.eq_replicate_iff.2 ⟨by omega, hf⟩).symm
    · simp only [if_true, encSlot, List.drop_succ_cons, List.drop_zero]
      simp only [slotLen, List.length_cons] at hB
      congr 1
      have hl : (List.drop (C.width h) B).length = nodeSz d (levsM d C h) * w := by simp; omega
      rw [show 1 + C.width h = C.width h + 1 by ring, List.drop_succ_cons,
        nodeEnts_of hd _ _ (by simp [bitsEnts]), ents_bitsEnts w _ _ hl, List.take_append_drop]

theorem offs_succ (h : ℕ) : offs d w C (h + 1) = offs d w C h + slotLen d w C h := by
  simp [offs, List.range_succ, List.sum_append]; ring

/-- Consecutive slices of a list reassemble a contiguous segment. -/
theorem slices_var (st : List Bool) : ∀ n, ((List.range n).map (fun h => (st.drop (offs d w C h)).take (slotLen d w C h))).flatten =
    (st.drop (offs d w C 0)).take (offs d w C n - offs d w C 0)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, slices_var st n, offs_succ]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    have h0 : offs d w C 0 ≤ offs d w C n := by simp [offs]
    rw [show offs d w C n + slotLen d w C n - offs d w C 0 = (offs d w C n - offs d w C 0) + slotLen d w C n by omega,
      List.take_add, List.drop_drop, show offs d w C 0 + (offs d w C n - offs d w C 0) = offs d w C n by omega]

theorem body_len (S : List (Option NP)) (hS : ∀ h ≤ C.p, ∀ Q, S.getD h none = some Q → GoodNP d w C h Q) :
    (body d w C S).length = offs d w C (C.p + 1) - (C.p + 1) := by
  unfold body offs
  rw [List.length_flatten, List.map_map]
  simp only [Nat.add_sub_cancel_left]
  congr 1
  refine List.map_congr_left (fun h hh => ?_)
  rw [List.mem_range] at hh
  exact encSlot_len h _ (hS h (by omega))

theorem encS_len (ℓ t : ℕ) (S : List (Option NP)) (hS : ∀ h ≤ C.p, ∀ Q, S.getD h none = some Q → GoodNP d w C h Q)
    (hℓ : offs d w C (C.p + 1) ≤ ℓ) : (encS d w C ℓ t S).length = ℓ := by
  unfold encS
  simp only [List.length_append, List.length_replicate, Parse.bitsBE_len, body_len S hS]
  have : C.p + 1 ≤ offs d w C (C.p + 1) := by simp [offs]
  omega

theorem decT_encS (ℓ t : ℕ) (S : List (Option NP)) (ht : t < 2 ^ (C.p + 1)) : decT C (encS d w C ℓ t S) = t := by
  unfold decT encS
  rw [List.append_assoc, List.take_left' (Parse.bitsBE_len _ _), Parse.valBE_bitsBE, Nat.mod_eq_of_lt ht]

theorem offs_mono {h h' : ℕ} (hh : h ≤ h') : offs d w C h ≤ offs d w C h' := by
  induction h' with
  | zero => rw [Nat.le_zero.1 hh]
  | succ h' ih =>
    rcases Nat.eq_or_lt_of_le hh with e | e
    · rw [e]
    · rw [offs_succ]; have := ih (by omega); omega

theorem decSlots_encS (hd : 0 < d) (hw : 1 ≤ w) (ℓ t : ℕ) (S : List (Option NP)) (hlen : S.length = C.p + 1)
    (hS : ∀ h ≤ C.p, ∀ Q, S.getD h none = some Q → GoodNP d w C h Q) :
    decSlots d w C (encS d w C ℓ t S) = S := by
  refine List.ext_getElem (by simp [decSlots, hlen]) (fun h h1 h2 => ?_)
  simp only [decSlots, List.getElem_map, List.getElem_range]
  have hh : h ≤ C.p := by simp [decSlots] at h1; omega
  set bs := (List.range (C.p + 1)).map (fun h => encSlot d w C h (S.getD h none)) with hbs
  have hlens : ∀ j < C.p + 1, (bs.getD j []).length = slotLen d w C j := by
    intro j hj
    rw [hbs, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
    exact encSlot_len j _ (hS j (by omega))
  have hoff : offs d w C h = (C.p + 1) + ((List.range h).map (fun j => (bs.getD j []).length)).sum := by
    unfold offs; congr 1; congr 1
    refine List.map_congr_left (fun j hj => ?_); rw [List.mem_range] at hj; rw [hlens j (by omega)]
  have hslice := flat_slice bs h (by simp [hbs]; omega)
  rw [hlens h (by omega)] at hslice
  have hblk : bs.getD h [] = encSlot d w C h (S.getD h none) := by
    rw [hbs, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  have hlenbody : bs.flatten.length = offs d w C (C.p + 1) - (C.p + 1) := by
    have := body_len (d := d) (w := w) (C := C) S hS; unfold body at this; rw [← hbs] at this; exact this
  have hle : offs d w C h + slotLen d w C h ≤ offs d w C (C.p + 1) := by
    rw [← offs_succ]; exact offs_mono (by omega)
  have hp1 : C.p + 1 ≤ offs d w C h := by simp [offs]
  set X := ((List.range h).map (fun j => (bs.getD j []).length)).sum with hX
  unfold encS
  simp only
  have hbody : body d w C S = bs.flatten := rfl
  rw [hbody, hoff, List.append_assoc, List.drop_append, Parse.bitsBE_len,
    List.drop_of_length_le (by rw [Parse.bitsBE_len]; omega), List.nil_append, Nat.add_sub_cancel_left,
    List.drop_append, List.take_append]
  have h3 : slotLen d w C h - (bs.flatten.drop X).length = 0 := by
    rw [List.length_drop, hlenbody]; omega
  rw [h3, List.take_zero, List.append_nil]
  have h4 : (bs.flatten.drop X).take (slotLen d w C h) = encSlot d w C h (S.getD h none) := by
    rw [← hblk]; exact hslice
  rw [h4, decSlot_enc hd hw h _ (hS h hh)]
  exact List.getD_eq_getElem _ _ h2

theorem encS_dec (hd : 0 < d) (ℓ : ℕ) (st : List Bool) (hf : fmtOK d w C ℓ st = true) :
    encS d w C ℓ (decT C st) (decSlots d w C st) = st := by
  simp only [fmtOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hf
  obtain ⟨⟨⟨hl, hoff⟩, hslots⟩, hpad⟩ := hf
  have hp1 : C.p + 1 ≤ offs d w C (C.p + 1) := by simp [offs]
  have h0 : offs d w C 0 = C.p + 1 := by simp [offs]
  -- the slots region
  have hbody : body d w C (decSlots d w C st) = (st.drop (C.p + 1)).take (offs d w C (C.p + 1) - (C.p + 1)) := by
    unfold body
    have hsv := slices_var (d := d) (w := w) (C := C) st (C.p + 1)
    rw [h0] at hsv
    rw [← hsv]
    congr 1
    refine List.map_congr_left (fun h hh => ?_)
    rw [List.mem_range] at hh
    have hg : (decSlots d w C st).getD h none = decSlot d w C h ((st.drop (offs d w C h)).take (slotLen d w C h)) := by
      rw [List.getD_eq_getElem _ _ (by simp [decSlots]; omega)]; simp [decSlots]
    rw [hg]
    refine encSlot_dec hd h _ ?_ (hslots h hh)
    have := offs_mono (d := d) (w := w) (C := C) (show h + 1 ≤ C.p + 1 by omega)
    rw [offs_succ] at this
    simp; omega
  have hT : bitsBE (C.p + 1) (decT C st) = st.take (C.p + 1) := by
    unfold decT
    have := bitsBE_valBE' (st.take (C.p + 1))
    rwa [List.length_take, min_eq_left (by omega)] at this
  have hP : st.drop (offs d w C (C.p + 1)) = List.replicate (ℓ - offs d w C (C.p + 1)) false := by
    refine List.eq_replicate_iff.2 ⟨by simp [hl], fun b hb => ?_⟩
    have := hpad b hb; simpa using this
  unfold encS
  simp only
  rw [hT, hbody]
  have hlen : (st.take (C.p + 1) ++ (st.drop (C.p + 1)).take (offs d w C (C.p + 1) - (C.p + 1))).length =
      offs d w C (C.p + 1) := by simp; omega
  rw [hlen, ← hP, ← List.take_add, show C.p + 1 + (offs d w C (C.p + 1) - (C.p + 1)) = offs d w C (C.p + 1) by omega]
  rw [List.take_append_drop]

/-- **Distinct well-formed states decode to distinct data.** -/
theorem dec_inj (hd : 0 < d) (ℓ : ℕ) (st st' : List Bool) (hf : fmtOK d w C ℓ st = true) (hf' : fmtOK d w C ℓ st' = true)
    (ht : decT C st = decT C st') (hS : decSlots d w C st = decSlots d w C st') : st = st' := by
  rw [← encS_dec hd ℓ st hf, ← encS_dec hd ℓ st' hf', ht, hS]

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_ver -/
section

/-! # Corollary 6.16, part 33: the Boolean node verifier -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS

def gOf (sm : Step × ℕ) : ℕ := sm.1.1 + sm.2

section
variable (d : ℕ)

/-- The entry bound on the box. -/
def validB (B g : ℕ) (π : LPf) : Bool :=
  (List.range (nT d g)).all (fun k => decide ((π.T (k / d / rowsG d g / d / d) (k / d / rowsG d g / d % d)
      (k / d / rowsG d g % d) (k / d % rowsG d g) (k % d)).natAbs ≤ B)) &&
  (List.range (nLc d g)).all (fun k => decide ((π.L (k / d / rowsG d g) (k / d % rowsG d g) (k % d)).natAbs ≤ B))

/-- The input commitment of step `i` as recomputed by the verifier. -/
def cin (W V : Mat) (C0 : Mat) (ss : List (Step × ℕ)) (πs : List LPf) (i : ℕ) : Mat :=
  if i = 0 then C0 else unvec d (derY d W V (gOf (ss.getD (i - 1) ((0, []), 0))) (πs.getD (i - 1) ⟨fun _ _ _ => 0, fun _ => 0⟩).L)

def eqMatB (A B : Mat) : Bool := (List.range (d * d)).all (fun k => decide (A (k / d) (k % d) = B (k / d) (k % d)))

/-- **The Boolean chain check.** `Qs i` is the digest used at step `i`. -/
def chainB (W V : Mat) (B : ℕ) (C0 : Mat) (Qs : ℕ → ℕ → ℕ → ℕ → Mat) (ss : List (Step × ℕ)) (πs : List LPf)
    (Cout : Mat) : Bool :=
  decide (πs.length = ss.length) &&
  (List.range ss.length).all (fun i =>
    validB d B (gOf (ss.getD i ((0, []), 0))) (πs.getD i ⟨fun _ _ _ => 0, fun _ => 0⟩) &&
    accB d W V (gOf (ss.getD i ((0, []), 0))) (cin d W V C0 ss πs i) (Qs i)
      (πs.getD i ⟨fun _ _ _ => 0, fun _ => 0⟩).T (πs.getD i ⟨fun _ _ _ => 0, fun _ => 0⟩).L) &&
  eqMatB d (cin d W V C0 ss πs ss.length) Cout

end

section
variable {d : ℕ}

theorem canon_sup (g : ℕ) (π : LPf) (h : canonP d g π = π) :
    (∀ r μ ν, Sup ((g + 1) * lB d) d (π.T r μ ν)) ∧ (∀ r, Sup ((g + 1) * lB d) d (π.L r)) := by
  constructor
  · intro r μ ν i j hij
    rw [← h]; simp only [canonP]; rw [if_neg]; omega
  · intro r i j hij
    rw [← h]; simp only [canonP]; rw [if_neg]; omega

theorem validB_iff (hd : 0 < d) (B g : ℕ) (π : LPf) (h : canonP d g π = π) :
    validB d B g π = true ↔ (∀ r μ ν i j, |π.T r μ ν i j| ≤ B) ∧ (∀ r i j, |π.L r i j| ≤ B) := by
  have hR : 0 < rowsG d g := by unfold rowsG; rw [lB_eq]; have := L0_pos hd; have := mC_pos hd; positivity
  have hT : ∀ r μ ν i j, π.T r μ ν i j = if r < d * d ∧ μ < d ∧ ν < d ∧ i < rowsG d g ∧ j < d then π.T r μ ν i j else 0 := by
    intro r μ ν i j; have := congrArg (fun π => LPf.T π r μ ν i j) h; simp only [canonP] at this; unfold rowsG; exact this.symm
  have hL : ∀ r i j, π.L r i j = if r < d * d ∧ i < rowsG d g ∧ j < d then π.L r i j else 0 := by
    intro r i j; have := congrArg (fun π => LPf.L π r i j) h; simp only [canonP] at this; unfold rowsG; exact this.symm
  unfold validB
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun r μ ν i j => ?_, fun r i j => ?_⟩
    · rw [hT]; split_ifs with hh
      · obtain ⟨hr, hμ, hν, hi, hj⟩ := hh
        have := h1 ((((r * d + μ) * d + ν) * rowsG d g + i) * d + j)
          (by unfold nT; exact enc_lt (enc_lt (enc_lt (enc_lt (by simpa [mul_comm, mul_assoc] using hr) hμ) hν) hi) hj)
        have e1 : (((r * d + μ) * d + ν) * rowsG d g + i) / rowsG d g = (r * d + μ) * d + ν := idx_div hi
        have e2 : (((r * d + μ) * d + ν) * rowsG d g + i) % rowsG d g = i := idx_mod hi
        simp only [idx_div hj, idx_mod hj, e1, e2, idx_div hν, idx_mod hν, idx_div hμ, idx_mod hμ] at this
        rw [Int.abs_eq_natAbs]; exact_mod_cast this
      · simp
    · rw [hL]; split_ifs with hh
      · obtain ⟨hr, hi, hj⟩ := hh
        have := h2 ((r * rowsG d g + i) * d + j) (by unfold nLc; exact enc_lt (enc_lt hr hi) hj)
        have e1 : (r * rowsG d g + i) / rowsG d g = r := idx_div hi
        have e2 : (r * rowsG d g + i) % rowsG d g = i := idx_mod hi
        simp only [idx_div hj, idx_mod hj, e1, e2] at this
        rw [Int.abs_eq_natAbs]; exact_mod_cast this
      · simp
  · rintro ⟨h1, h2⟩
    refine ⟨fun k _ => ?_, fun k _ => ?_⟩
    · have := h1 (k / d / rowsG d g / d / d) (k / d / rowsG d g / d % d) (k / d / rowsG d g % d) (k / d % rowsG d g) (k % d)
      rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
    · have := h2 (k / d / rowsG d g) (k / d % rowsG d g) (k % d)
      rw [Int.abs_eq_natAbs] at this; exact_mod_cast this

theorem eqMatB_iff (hd : 0 < d) (A B : Mat) (hA : Sup d d A) (hB : Sup d d B) : eqMatB d A B = true ↔ A = B := by
  unfold eqMatB
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h; funext i j
    by_cases hij : i < d ∧ j < d
    · have := h (i * d + j) (enc_lt hij.1 hij.2); rwa [idx_div hij.2, idx_mod hij.2] at this
    · rw [hA i j (by omega), hB i j (by omega)]
  · intro h k _; rw [h]

theorem cin_succ (W V C0 : Mat) (sm : Step × ℕ) (ss : List (Step × ℕ)) (π : LPf) (πs : List LPf) (i : ℕ) :
    cin d W V C0 (sm :: ss) (π :: πs) (i + 1) = cin d W V (unvec d (derY d W V (gOf sm) π.L)) ss πs i := by
  unfold cin
  rcases i with _ | i
  · simp
  · simp

theorem unvec_sup (y : ℕ → ℤ) : Sup d d (unvec d y) := by
  intro i j h; simp only [unvec]; rw [if_neg]; omega

/-- **The Boolean chain check is the chain acceptance.** -/
theorem chainB_iff (hd : 0 < d) (W V : Mat) (B : ℕ) (Cout : Mat) (hCout : Sup d d Cout) :
    ∀ (ss : List (Step × ℕ)) (πs : List LPf) (C0 : Mat) (Qs : ℕ → ℕ → ℕ → ℕ → Mat), Sup d d C0 →
      Canon d ss πs → (∀ i < ss.length, Qs i = hQ d W V (ss.getD i ((0, []), 0)).1.1
        (tauOf (ss.getD i ((0, []), 0)).1.2) (ss.getD i ((0, []), 0)).1.2.length (ss.getD i ((0, []), 0)).2) →
      (chainB d W V B C0 Qs ss πs Cout = true ↔ chainOK d W V B C0 ss πs Cout)
  | [], [], C0, Qs, hC0, _, _ => by
    simp only [chainB, List.length_nil, decide_true, List.range_zero, List.all_nil, Bool.true_and, chainOK]
    rw [show cin d W V C0 [] [] 0 = C0 by simp [cin], eqMatB_iff hd _ _ hC0 hCout, eq_comm]
  | sm :: ss, π :: πs, C0, Qs, hC0, hc, hQ => by
    obtain ⟨hc1, hc2⟩ := List.forall₂_cons.1 hc
    have ih := chainB_iff hd W V B Cout hCout ss πs (unvec d (derY d W V (gOf sm) π.L)) (fun i => Qs (i + 1)) (unvec_sup _) hc2
      (fun i hi => by have := hQ (i + 1) (by simp; omega); simpa using this)
    obtain ⟨sp1, sp2⟩ := canon_sup _ _ hc1
    have hQ0 := hQ 0 (by simp)
    simp only [List.getD_cons_zero] at hQ0
    have e : chainB d W V B C0 Qs (sm :: ss) (π :: πs) Cout =
        ((validB d B (gOf sm) π && accB d W V (gOf sm) C0 (Qs 0) π.T π.L) &&
        chainB d W V B (unvec d (derY d W V (gOf sm) π.L)) (fun i => Qs (i + 1)) ss πs Cout) := by
      unfold chainB
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.range_succ_eq_map, List.all_cons, List.all_map,
        Function.comp_def, List.getD_cons_zero, List.getD_cons_succ, cin_succ]
      simp only [show cin d W V C0 (sm :: ss) (π :: πs) 0 = C0 by simp [cin]]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true]; tauto
    rw [e, Bool.and_eq_true, Bool.and_eq_true, ih, show gOf sm = sm.1.1 + sm.2 from rfl, validB_iff hd _ _ _ hc1, accB_iff hd]
    simp only [chainOK, ValidP, gOf] at *
    rw [hQ0]
    constructor
    · rintro ⟨⟨⟨b1, b2⟩, a⟩, c⟩; exact ⟨⟨sp1, sp2, b1, b2⟩, a, c⟩
    · rintro ⟨⟨_, _, b1, b2⟩, a, c⟩; exact ⟨⟨⟨b1, b2⟩, a⟩, c⟩
  | [], _ :: _, _, _, _, hc, _ => by simp [Canon] at hc
  | _ :: _, [], _, _, _, hc, _ => by simp [Canon] at hc

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_vbits -/
section

/-! # Corollary 6.16, part 34: the state verifier on strings -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS

section
variable (d w : ℕ) (C : RTC)

/-- The digest used at step `i` of the node at height `h`. -/
def digests (W V : Mat) (h i : ℕ) : ℕ → ℕ → ℕ → Mat :=
  let sm := (levsM d C h).getD i ((0, []), 0)
  hQ d W V sm.1.1 (tauOf sm.1.2) sm.1.2.length sm.2

/-- **The verifier** on a state string `st` at time `t`. -/
def verBits (W V : Mat) (B ℓ t : ℕ) (st : List Bool) : Bool :=
  fmtOK d w C ℓ st && decide (decT C st = t) && decide (t ≤ 2 ^ C.p) &&
  (List.range (C.p + 1)).all (fun h =>
    match (decSlots d w C st).getD h none with
    | none => !bit t h
    | some P => bit t h && chainB d W V B (icom d W C.p (t / 2 ^ h - 1) h) (digests d C W V h)
        (levsM d C h) P.πs (bcom d W (ew P.y)))

end

section
variable {d w : ℕ} {C : RTC}

theorem cU_sup (hd : 0 < d) (W : Mat) (hW : Sup d (mC d) W) : ∀ h c, Sup d d (cU d W h c)
  | 0, c => bcom_sup hd W hW _
  | h + 1, c => node_sup hd W hW _ _

theorem cP_sup (hd : 0 < d) (W : Mat) (hW : Sup d (mC d) W) (p : ℕ) : ∀ h c, Sup d d (cP d W p h c)
  | 0, c => fun i j _ => rfl
  | h + 1, c => by simp only [cP]; split_ifs <;> exact node_sup hd W hW _ _

theorem icom_sup (hd : 0 < d) (W : Mat) (hW : Sup d (mC d) W) (p K h : ℕ) : Sup d d (icom d W p K h) := by
  intro i j hij
  simp only [icom, Pi.add_apply, Finset.sum_apply]
  rw [cU_sup hd W hW h 0 i j hij, zero_add]
  refine sum_eq_zero (fun c _ => ?_)
  split_ifs
  · exact cU_sup hd W hW h c i j hij
  · rfl
  · exact cP_sup hd W hW p h c i j hij
  · rfl

theorem decSlot_len (h : ℕ) (B : List Bool) (hB : B.length = slotLen d w C h) (P : NP)
    (hP : decSlot d w C h B = some P) : P.y.length = C.width h := by
  unfold decSlot at hP
  split_ifs at hP
  cases hP
  simp only [List.length_take, List.length_drop, hB, slotLen]; omega

theorem decSlots_getD (st : List Bool) (h : ℕ) (hh : h ≤ C.p) :
    (decSlots d w C st).getD h none = decSlot d w C h ((st.drop (offs d w C h)).take (slotLen d w C h)) := by
  rw [List.getD_eq_getElem _ _ (by simp [decSlots]; omega)]; simp [decSlots]

theorem decSlot_canon (hd : 0 < d) (h : ℕ) (B : List Bool) (P : NP) (hP : decSlot d w C h B = some P) :
    Canon d (levsM d C h) P.πs := by
  unfold decSlot at hP; split_ifs at hP; cases hP; exact nodeOf_canon hd _ _

/-- **Soundness of the string verifier**: acceptance gives the verification of the decoded slots. -/
theorem verBits_sound (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (B ℓ t : ℕ) (st : List Bool)
    (hv : verBits d w C W V B ℓ t st = true) :
    fmtOK d w C ℓ st = true ∧ decT C st = t ∧ vslots d W V B C t (decSlots d w C st) := by
  simp only [verBits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hv
  obtain ⟨⟨⟨hf, ht⟩, htp⟩, hs⟩ := hv
  refine ⟨hf, ht, htp, by simp [decSlots], fun h hh => ?_⟩
  have hsl := hs h (by omega)
  have hlen : ((st.drop (offs d w C h)).take (slotLen d w C h)).length = slotLen d w C h := by
    simp only [fmtOK, Bool.and_eq_true, decide_eq_true_eq] at hf
    have := offs_mono (d := d) (w := w) (C := C) (show h + 1 ≤ C.p + 1 by omega)
    rw [offs_succ] at this
    simp; omega
  rw [decSlots_getD st h hh] at hsl ⊢
  rcases hd' : decSlot d w C h ((st.drop (offs d w C h)).take (slotLen d w C h)) with _ | P
  · rw [hd'] at hsl; simp at hsl; exact ⟨by simp [hsl], fun P hP => by simp at hP⟩
  · rw [hd'] at hsl
    simp only [Bool.and_eq_true] at hsl
    obtain ⟨hb, hc⟩ := hsl
    refine ⟨by simp [hb], fun Q hQ => ?_⟩
    cases hQ
    have hcan := decSlot_canon hd h _ P hd'
    have hy := decSlot_len h _ hlen P hd'
    refine ⟨hcan, hy, ?_⟩
    exact (chainB_iff hd W V B _ (bcom_sup hd W hW _) _ _ _ (digests d C W V h) (icom_sup hd W hW _ _ _) hcan
      (fun i _ => rfl)).1 hc

theorem slice_encS (ℓ t : ℕ) (S : List (Option NP)) (hS : ∀ h ≤ C.p, ∀ Q, S.getD h none = some Q → GoodNP d w C h Q)
    (h : ℕ) (hh : h ≤ C.p) :
    ((encS d w C ℓ t S).drop (offs d w C h)).take (slotLen d w C h) = encSlot d w C h (S.getD h none) := by
  set bs := (List.range (C.p + 1)).map (fun h => encSlot d w C h (S.getD h none)) with hbs
  have hlens : ∀ j < C.p + 1, (bs.getD j []).length = slotLen d w C j := by
    intro j hj
    rw [hbs, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
    exact encSlot_len j _ (hS j (by omega))
  have hoff : offs d w C h = (C.p + 1) + ((List.range h).map (fun j => (bs.getD j []).length)).sum := by
    unfold offs; congr 1; congr 1
    refine List.map_congr_left (fun j hj => ?_); rw [List.mem_range] at hj; rw [hlens j (by omega)]
  have hslice := flat_slice bs h (by simp [hbs]; omega)
  rw [hlens h (by omega)] at hslice
  have hblk : bs.getD h [] = encSlot d w C h (S.getD h none) := by
    rw [hbs, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  have hlenbody : bs.flatten.length = offs d w C (C.p + 1) - (C.p + 1) := by
    have := body_len (d := d) (w := w) (C := C) S hS; unfold body at this; rw [← hbs] at this; exact this
  have hle : offs d w C h + slotLen d w C h ≤ offs d w C (C.p + 1) := by
    rw [← offs_succ]; exact offs_mono (by omega)
  have hp1 : C.p + 1 ≤ offs d w C h := by simp [offs]
  set X := ((List.range h).map (fun j => (bs.getD j []).length)).sum with hX
  unfold encS
  simp only
  have hbody : body d w C S = bs.flatten := rfl
  rw [hbody, hoff, List.append_assoc, List.drop_append, Parse.bitsBE_len,
    List.drop_of_length_le (by rw [Parse.bitsBE_len]; omega), List.nil_append, Nat.add_sub_cancel_left,
    List.drop_append, List.take_append]
  have h3 : slotLen d w C h - (bs.flatten.drop X).length = 0 := by
    rw [List.length_drop, hlenbody]; omega
  rw [h3, List.take_zero, List.append_nil, ← hblk]; exact hslice

theorem pad_encS (ℓ t : ℕ) (S : List (Option NP)) (hS : ∀ h ≤ C.p, ∀ Q, S.getD h none = some Q → GoodNP d w C h Q) :
    (encS d w C ℓ t S).drop (offs d w C (C.p + 1)) = List.replicate (ℓ - offs d w C (C.p + 1)) false := by
  unfold encS
  simp only
  have hx : (bitsBE (C.p + 1) t ++ body d w C S).length = offs d w C (C.p + 1) := by
    simp only [List.length_append, Parse.bitsBE_len, body_len S hS]
    have : C.p + 1 ≤ offs d w C (C.p + 1) := by simp [offs]
    omega
  rw [hx, ← hx, List.drop_left, hx]

/-- **Completeness of the string verifier** on honest states. -/
theorem verBits_honest (hd : 0 < d) (hw : 1 ≤ w) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V)
    (hW : Bin W) (hV : Bin V) (B ℓ : ℕ) (hC : C.WF) (hL : C.size + 2 ≤ L0 d)
    (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B) (hBw : B < 2 ^ (w - 1)) (hℓ : offs d w C (C.p + 1) ≤ ℓ)
    (t : ℕ) (ht : t ≤ 2 ^ C.p) :
    verBits d w C W V B ℓ t (encS d w C ℓ t (slotsH d W V C t)) = true := by
  have hv := vslots_honest hd W V hWs hVs hW hV B C hC hL hB t ht
  -- honest slots are well sized
  have hgood : ∀ h ≤ C.p, ∀ Q, (slotsH d W V C t).getD h none = some Q → GoodNP d w C h Q := by
    intro h hh Q hQ
    obtain ⟨_, n1⟩ := (hv.2.2 h hh).2 Q hQ
    have hQ' : Q = hnode d W V C h (t / 2 ^ h - 1) := by
      simp only [slotsH, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show h < C.p + 1 by omega),
        Option.map_some, Option.getD_some] at hQ
      split_ifs at hQ; cases hQ; rfl
    subst hQ'
    obtain ⟨hy, hc⟩ := node_complete' hd W V hWs hVs hW hV B C h (t / 2 ^ h - 1) hC hL hh
      (hB.trans' (Nat.pow_le_pow_right (Nat.one_le_pow _ _ ((Sz_facts hd _).2.2.2.2.2)) (by omega)))
    have hval := hcan_valid W V B _ _ _ _ hc
    refine ⟨n1.1, hcan_canon W V _ _, fun v hv' => ?_⟩
    -- entries of the stored tables are bounded by `B`
    simp only [hnode] at hv' hval
    have key : ∀ (ss : List (Step × ℕ)) (πs : List LPf), List.Forall₂ (fun sm π => ValidP d B (sm.1.1 + sm.2) π) ss πs →
        ∀ v ∈ nodeEnts d ss πs, |v| ≤ B := by
      intro ss πs hf
      induction hf with
      | nil => intro v hv; simp [nodeEnts] at hv
      | cons hπ _ ih =>
        intro v hv
        simp only [nodeEnts, List.zipWith_cons_cons, List.flatten_cons, List.mem_append] at hv ih
        rcases hv with hv | hv
        · simp only [stepEnts, List.mem_append, List.mem_map, List.mem_range] at hv
          rcases hv with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
          · exact hπ.2.2.1 _ _ _ _ _
          · exact hπ.2.2.2 _ _ _
        · exact ih v hv
    have := key _ _ hval v hv'
    have : (B : ℤ) < 2 ^ (w - 1) := by exact_mod_cast hBw
    linarith
  simp only [verBits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨?_, decT_encS ℓ t _ (lt_of_le_of_lt ht (Nat.pow_lt_pow_right (by norm_num) (by omega)))⟩, ht⟩, fun h hh => ?_⟩
  · simp only [fmtOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨encS_len ℓ t _ hgood hℓ, hℓ⟩, fun h hh => ?_⟩, fun b hb => ?_⟩
    · rw [slice_encS ℓ t _ hgood h (by omega)]
      cases (slotsH d W V C t).getD h none <;> simp [encSlot, slotFmt]
    · rw [pad_encS ℓ t _ hgood, List.mem_replicate] at hb; rw [hb.2]; rfl
  · rw [decSlots_encS hd hw ℓ t _ (by simp [slotsH]) hgood]
    obtain ⟨hnone, hsome⟩ := hv.2.2 h (by omega)
    rcases hS : (slotsH d W V C t).getD h none with _ | P
    · simp only; rw [Bool.not_eq_true']; exact hnone.1 hS
    · simp only [Bool.and_eq_true]
      obtain ⟨hcan, hy, hch⟩ := hsome P hS
      refine ⟨(by by_contra hb; rw [Bool.not_eq_true] at hb; rw [hnone.2 hb] at hS; cases hS), ?_⟩
      exact (chainB_iff hd W V B _ (bcom_sup hd W hWs _) _ _ _ (digests d C W V h) (icom_sup hd W hWs _ _ _) hcan
        (fun i _ => rfl)).2 hch

/-- **Uniqueness on strings**: two different accepted states at the same time give a short kernel vector. -/
theorem verBits_unique (hd : 0 < d) (W V : Mat) (hWs : Sup d (mC d) W) (hV : Bin V) (B ℓ t : ℕ) (hB1 : 1 ≤ B)
    (hwid : ∀ h ≤ C.p, C.width h < L0 d) (st st' : List Bool)
    (h1 : verBits d w C W V B ℓ t st = true) (h2 : verBits d w C W V B ℓ t st' = true) (hne : st ≠ st') :
    Kern d W V (2 * B) := by
  obtain ⟨f1, t1, v1⟩ := verBits_sound hd W V hWs B ℓ t st h1
  obtain ⟨f2, t2, v2⟩ := verBits_sound hd W V hWs B ℓ t st' h2
  refine vslots_unique hd W V hV B hB1 C hwid t _ _ v1 v2 (fun hS => hne ?_)
  exact dec_inj hd ℓ st st' f1 f2 (by rw [t1, t2]) hS

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_updc -/
section

/-! # Corollary 6.16, part 35: the clamped update -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS

section
variable (d : ℕ)

def zeroLP : LPf := ⟨fun _ _ _ => 0, fun _ => 0⟩

/-- Zero a stored layer proof whose entries exceed `B`. -/
def clampLP (B g : ℕ) (π : LPf) : LPf := if validB d B g π then π else zeroLP

/-- Zero an explicit vector unless its first `n` entries are in `[-1, 1]`. -/
def clampV (n : ℕ) (X : Vec) : Vec :=
  if (List.range n).all (fun l => decide ((X l).natAbs ≤ 1)) then X else 0

/-- Clamped honest proofs along a chain. -/
def hcanC (W V : Mat) (B : ℕ) : List (Step × ℕ) → Vec → List LPf
  | [], _ => []
  | (s, m) :: ss, X =>
    clampLP d B (s.1 + m) (canonP d (s.1 + m) (toLPf (hP d W V s.1 (tauOf s.2) s.2.length m (clampV (len d (s.1 + m)) X)))) ::
      hcanC W V B ss (bwS d s (clampV (len d (s.1 + m)) X))

def mergedListC (W V : Mat) (B : ℕ) : List (Step × ℕ) → List Mat → List Mat → List LPf → List LPf → List LPf
  | (s, m) :: ss, c0 :: cs0, c1 :: cs1, π0 :: πs0, π1 :: πs1 =>
    clampLP d B (s.1 + m + 1) (nmergeStep d W V (s.1 + m) (hQ d W V s.1 (tauOf s.2) s.2.length m) c0 c1 π0 π1) ::
      mergedListC W V B ss cs0 cs1 πs0 πs1
  | _, _, _, _, _ => []

def nmergeNodeC (W V : Mat) (B : ℕ) (C : RTC) (h K : ℕ) (y0 y1 : List Bool) (πs0 πs1 : List LPf) : List LPf :=
  mergedListC d W V B (levsM d C h)
      (chainC d W V (icom d W C.p (2 * K) h) (levsM d C h) πs0)
      (chainC d W V (icom d W C.p (2 * K + 1) h) (levsM d C h) πs1) πs0 πs1 ++
    hcanC d W V B ((lev d C (h + 1)).map (fun s => (s, 0))) (cat2 (L0 d) (ew y0) (ew y1))

def mergeNPC (W V : Mat) (B : ℕ) (C : RTC) (h K : ℕ) (L R : NP) : NP :=
  ⟨(C.combAt (h + 1)).eval (L.y ++ R.y), nmergeNodeC d W V B C h K L.y R.y L.πs R.πs⟩

def leafNPC (W V : Mat) (B : ℕ) (C : RTC) (t : ℕ) : NP :=
  ⟨C.nodeVal 0 (bitsBE C.p t), hcanC d W V B (levsM d C 0) (inp d C.p t 0)⟩

def goC (W V : Mat) (B : ℕ) (C : RTC) (t : ℕ) : ℕ → Option NP → List (Option NP) → List (Option NP)
  | _, _, [] => []
  | h, some P, some L :: ss => none :: goC W V B C t (h + 1) (some (mergeNPC d W V B C h ((t + 1) / 2 ^ (h + 1) - 1) L P)) ss
  | h, some P, none :: ss => some P :: goC W V B C t (h + 1) none ss
  | h, none, s :: ss => s :: goC W V B C t (h + 1) none ss

/-- **The clamped update** on slots. -/
def updC (W V : Mat) (B : ℕ) (C : RTC) (t : ℕ) (S : List (Option NP)) : List (Option NP) :=
  goC d W V B C t 0 (some (leafNPC d W V B C t)) S

end

section
variable {d : ℕ}

theorem clampLP_eq (hd : 0 < d) (B g : ℕ) (π : LPf) (hc : canonP d g π = π)
    (hb : (∀ r μ ν i j, |π.T r μ ν i j| ≤ B) ∧ (∀ r i j, |π.L r i j| ≤ B)) : clampLP d B g π = π := by
  unfold clampLP; rw [if_pos ((validB_iff hd B g π hc).2 hb)]

theorem clampV_eq (n : ℕ) (X : Vec) (h : ∀ l < n, |X l| ≤ 1) : clampV n X = X := by
  unfold clampV; rw [if_pos]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro l hl; have := h l hl; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this

theorem hcanC_eq (W V : Mat) (B : ℕ) : ∀ (ss : List (Step × ℕ)) (X : Vec), ChainB d ss X →
    List.Forall₂ (fun sm π => validB d B (gOf sm) π = true) ss (hcan d W V ss X) → hcanC d W V B ss X = hcan d W V ss X
  | [], _, _, _ => rfl
  | (s, m) :: ss, X, hb, hv => by
    obtain ⟨hv1, hv2⟩ := List.forall₂_cons.1 hv
    have hX : clampV (len d (s.1 + m)) X = X := clampV_eq _ X hb.1
    simp only [hcanC, hcan, hX]
    rw [clampLP, if_pos (show validB d B (s.1 + m) _ = true from hv1), hcanC_eq W V B ss _ hb.2 hv2]

theorem chainB_cons_inv (A B : List (Step × ℕ)) (X : Vec) (h : ChainB d (A ++ B) X) : ChainB d B (runS d (A.map Prod.fst) X) := by
  induction A generalizing X with
  | nil => exact h
  | cons sm A ih => obtain ⟨s, m⟩ := sm; exact ih _ h.2

theorem chainB_congr (hd : 0 < d) : ∀ (ss : List (Step × ℕ)) (M : ℕ) (X X' : Vec), ConsTo M ss 0 → (∀ s ∈ ss, StepOK d s.1) →
    (∀ l < len d M, X l = X' l) → ChainB d ss X → ChainB d ss X'
  | [], _, _, _, _, _, _, _ => trivial
  | (s, m) :: ss, M, X, X', hc, hok, hx, hb => by
    obtain ⟨hM, hc'⟩ := hc
    subst hM
    have hs := hok (s, m) (by simp)
    refine ⟨fun l hl => by rw [← hx l hl]; exact hb.1 l hl, ?_⟩
    exact chainB_congr hd ss m _ _ hc' (fun s' hs' => hok s' (by simp [hs']))
      (fun l hl' => (bwS_half hd s hs m X X' (vsh (len d (s.1 + m)) X) ⟨hx, fun l _ => rfl⟩).1 l hl') hb.2

theorem valid_of_chain (hd : 0 < d) (W V : Mat) (B : ℕ) : ∀ (ss : List (Step × ℕ)) (X : Vec) (Cin Cout : Mat),
    chainOK d W V B Cin ss (hprfs d W V ss X) Cout →
    List.Forall₂ (fun sm π => validB d B (gOf sm) π = true) ss (hcan d W V ss X) := by
  intro ss X Cin Cout h
  have hv := hcan_valid W V B ss X Cin Cout h
  have hc := hcan_canon (d := d) W V ss X
  clear h
  induction ss generalizing X with
  | nil => exact List.Forall₂.nil
  | cons sm ss ih =>
    obtain ⟨s, m⟩ := sm
    simp only [hcan] at hv hc ⊢
    obtain ⟨v1, v2⟩ := List.forall₂_cons.1 hv
    obtain ⟨c1, c2⟩ := List.forall₂_cons.1 hc
    exact List.Forall₂.cons ((validB_iff hd B _ _ c1).2 ⟨v1.2.2.1, v1.2.2.2⟩) (ih _ v2 c2)

/-- The two parts of an honest merge (from the proof of `node_merge_honest`). -/
theorem nm_parts (hd : 0 < d) (W V : Mat) (hW : Sup d (mC d) W) (hV : Sup d (mC d) V)
    (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (h K : ℕ) (hh : h + 1 ≤ C.p) :
    mergedList d W V (levsM d C h)
        (chainC d W V (icom d W C.p (2 * K) h) (levsM d C h) (hcan d W V (levsM d C h) (inp d C.p (2 * K) h)))
        (chainC d W V (icom d W C.p (2 * K + 1) h) (levsM d C h) (hcan d W V (levsM d C h) (inp d C.p (2 * K + 1) h)))
        (hcan d W V (levsM d C h) (inp d C.p (2 * K) h)) (hcan d W V (levsM d C h) (inp d C.p (2 * K + 1) h)) =
      hcan d W V ((levsM d C h).map (fun sm => (sm.1, sm.2 + 1))) (inp d C.p K (h + 1)) ∧
    (∀ (X : Vec), (∀ l < len d 1, X l = cat2 (L0 d) (ew (C.nodeVal h (bitsBE (C.p - h) (2 * K))))
        (ew (C.nodeVal h (bitsBE (C.p - h) (2 * K + 1)))) l) →
      ChainB d ((lev d C (h + 1)).map (fun s => (s, 0))) (runS d (levs d C h) (inp d C.p K (h + 1))) ∧
      (∀ l < len d 1, runS d (levs d C h) (inp d C.p K (h + 1)) l = X l)) := by
  have hp : C.p < L0 d := by
    have : C.leaf.size ≤ C.size := by simp [RTC.size]
    simp only [Circuit.size] at this; rw [← hC.2.2.1]; omega
  obtain ⟨ch, oh⟩ := consTo_levsM hd C hC hL h (2 * K) (by omega)
  refine ⟨?_, fun X hX => ⟨?_, fun l hl => ?_⟩⟩
  · rw [← icom_eq hd W C.p (2 * K) h hp, ← icom_eq hd W C.p (2 * K + 1) h hp,
      chainC_hcan hd W V hW hV _ h _ ch oh, chainC_hcan hd W V hW hV _ h _ ch oh]
    exact merged_honest hd W V hW hV _ h 0 _ _ _ ch oh (inp_half hd C.p K h)
  · obtain ⟨-, -, b1⟩ := node_chain hd C hC hL (h + 1) K hh (h + 1) le_rfl
    have e : levsMk d C (h + 1) (h + 1) = (levsM d C h).map (fun sm => (sm.1, sm.2 + 1)) ++ (lev d C (h + 1)).map (fun s => (s, 0)) := by
      rw [← levsM_succ]; rfl
    rw [e] at b1
    have := chainB_cons_inv _ _ _ b1
    have hf : ((levsM d C h).map (fun sm => (sm.1, sm.2 + 1))).map Prod.fst = levs d C h := by
      rw [List.map_map]; exact levsMk_fst C h h
    rwa [hf] at this
  · have te := tree_eval hd C hC hL (h + 1) K hh h (by omega)
    rw [show h + 1 - h = 1 by omega, pow_one] at te
    have hl' : l < 2 * L0 d := by simp [len] at hl; omega
    have hL0 := L0_pos hd
    have := te (l / L0 d) (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hl')) (l % L0 d) (Nat.mod_lt _ hL0)
    rw [Nat.div_add_mod'] at this
    rw [this, hX l hl]
    simp only [nodeBlk, cat2]
    by_cases h0 : l < L0 d
    · rw [if_pos h0, Nat.div_eq_of_lt h0, Nat.mod_eq_of_lt h0, mul_comm K 2, add_zero]
    · rw [if_neg h0]
      have e1 : l / L0 d = 1 := by rw [Nat.div_eq_iff (L0_pos hd)]; constructor <;> omega
      have e2 : l % L0 d = l - L0 d := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [e1, e2, mul_comm K 2]

theorem mergedListC_eq (W V : Mat) (B : ℕ) : ∀ (ss : List (Step × ℕ)) (cs0 cs1 : List Mat) (πs0 πs1 : List LPf),
    List.Forall₂ (fun sm π => validB d B (gOf sm + 1) π = true) ss (mergedList d W V ss cs0 cs1 πs0 πs1) →
    mergedListC d W V B ss cs0 cs1 πs0 πs1 = mergedList d W V ss cs0 cs1 πs0 πs1
  | (s, m) :: ss, c0 :: cs0, c1 :: cs1, π0 :: πs0, π1 :: πs1, h => by
    simp only [mergedList] at h
    obtain ⟨h1, h2⟩ := List.forall₂_cons.1 h
    simp only [mergedListC, mergedList]
    rw [clampLP, if_pos (show validB d B (s.1 + m + 1) _ = true from h1), mergedListC_eq W V B ss _ _ _ _ h2]
  | [], _, _, _, _, _ => by simp [mergedListC, mergedList]
  | _ :: _, [], _, _, _, _ => by simp [mergedListC, mergedList]
  | _ :: _, _ :: _, [], _, _, _ => by simp [mergedListC, mergedList]
  | _ :: _, _ :: _, _ :: _, [], _, _ => by simp [mergedListC, mergedList]
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _ => by simp [mergedListC, mergedList]

/-- Validity of all stored proofs of an honest node. -/
theorem hnode_valid (hd : 0 < d) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V) (hW : Bin W) (hV : Bin V)
    (B : ℕ) (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B)
    (h K : ℕ) (hh : h ≤ C.p) :
    List.Forall₂ (fun sm π => validB d B (gOf sm) π = true) (levsM d C h) (hcan d W V (levsM d C h) (inp d C.p K h)) := by
  obtain ⟨_, hc⟩ := node_complete' hd W V hWs hVs hW hV B C h K hC hL hh
    (hB.trans' (Nat.pow_le_pow_right (Nat.one_le_pow _ _ ((Sz_facts hd _).2.2.2.2.2)) (by omega)))
  exact valid_of_chain hd W V B _ _ _ _ hc

theorem leafNPC_honest (hd : 0 < d) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V) (hW : Bin W) (hV : Bin V)
    (B : ℕ) (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B) (t : ℕ) :
    leafNPC d W V B C t = hnode d W V C 0 t := by
  obtain ⟨-, -, b1⟩ := node_chain hd C hC hL 0 t (Nat.zero_le _) 0 le_rfl
  change ChainB d (levsM d C 0) _ at b1
  simp only [leafNPC, hnode, Nat.sub_zero]
  rw [hcanC_eq W V B _ _ b1 (hnode_valid hd W V hWs hVs hW hV B C hC hL hB 0 t (Nat.zero_le _))]

theorem forall2_split {α β : Type} {R : α → β → Prop} (A A' : List α) (B : List β)
    (h : List.Forall₂ R (A ++ A') B) : List.Forall₂ R A (B.take A.length) ∧ List.Forall₂ R A' (B.drop A.length) := by
  have := List.forall₂_take A.length h
  have h2 := List.forall₂_drop A.length h
  rw [List.take_left] at this; rw [List.drop_left] at h2
  exact ⟨this, h2⟩

theorem hcan_len (W V : Mat) : ∀ (ss : List (Step × ℕ)) (X : Vec), (hcan d W V ss X).length = ss.length
  | [], _ => rfl
  | (s, m) :: ss, X => by simp [hcan, hcan_len W V ss]

theorem mergeNPC_honest (hd : 0 < d) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V) (hW : Bin W) (hV : Bin V)
    (B : ℕ) (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B)
    (h K : ℕ) (hh : h + 1 ≤ C.p) :
    mergeNPC d W V B C h K (hnode d W V C h (2 * K)) (hnode d W V C h (2 * K + 1)) = hnode d W V C (h + 1) K := by
  obtain ⟨p1, p2⟩ := nm_parts hd W V hWs hVs C hC hL h K hh
  have hval := hnode_valid hd W V hWs hVs hW hV B C hC hL hB (h + 1) K hh
  rw [levsM_succ, hcan_append] at hval
  obtain ⟨v1, v2⟩ := forall2_split _ _ _ hval
  rw [List.take_left' (hcan_len W V _ _)] at v1
  rw [List.drop_left' (hcan_len W V _ _)] at v2
  have hfst : ((levsM d C h).map (fun sm => (sm.1, sm.2 + 1))).map Prod.fst = levs d C h := by
    rw [List.map_map]; exact levsMk_fst C h h
  rw [hfst] at v2
  -- the fresh part
  have hcons : ConsTo 1 ((lev d C (h + 1)).map (fun s => (s, 0))) 0 := by
    have hlev : lev d C (h + 1) = (1, firstLayer (L0 d) (C.width h)) :: (circLayers (C.combAt (h + 1))).map (fun l => (0, l)) := by
      simp [lev]
    rw [hlev, List.map_cons, List.map_map]
    exact ⟨rfl, by simpa [Function.comp_def] using consTo_zero 0 (circLayers (C.combAt (h + 1)))⟩
  obtain ⟨-, ok1⟩ := consTo_levsM hd C hC hL (h + 1) K hh
  have hsplit : ∀ s ∈ (lev d C (h + 1)).map (fun s => (s, 0)), StepOK d s.1 := by
    intro s hs; rw [levsM_succ] at ok1; exact ok1 s (List.mem_append_right _ hs)
  set Xc := cat2 (L0 d) (ew (C.nodeVal h (bitsBE (C.p - h) (2 * K)))) (ew (C.nodeVal h (bitsBE (C.p - h) (2 * K + 1))))
  obtain ⟨cb, hag⟩ := p2 Xc (fun l _ => rfl)
  have hfresh : hcan d W V ((lev d C (h + 1)).map (fun s => (s, 0))) Xc =
      hcan d W V ((lev d C (h + 1)).map (fun s => (s, 0))) (runS d (levs d C h) (inp d C.p K (h + 1))) :=
    hcan_congr hd W V _ 1 _ _ hcons hsplit (fun l hl => (hag l hl).symm)
  have cbX : ChainB d ((lev d C (h + 1)).map (fun s => (s, 0))) Xc := chainB_congr hd _ 1 _ _ hcons hsplit hag cb
  have hC1 : hcanC d W V B ((lev d C (h + 1)).map (fun s => (s, 0))) Xc = hcan d W V ((lev d C (h + 1)).map (fun s => (s, 0))) Xc := by
    refine hcanC_eq W V B _ _ cbX ?_
    rw [hfresh]; exact v2
  have hM1 := mergedListC_eq (d := d) W V B (levsM d C h) _ _ _ _ (by
    rw [p1]
    have : ∀ (ss : List (Step × ℕ)) (πs : List LPf), List.Forall₂ (fun sm π => validB d B (gOf sm) π = true)
        (ss.map (fun sm => (sm.1, sm.2 + 1))) πs → List.Forall₂ (fun sm π => validB d B (gOf sm + 1) π = true) ss πs := by
      intro ss πs hf
      induction ss generalizing πs with
      | nil => cases hf; exact List.Forall₂.nil
      | cons sm ss ih =>
        cases hf with
        | cons h1 h2 => exact List.Forall₂.cons (by simpa [gOf, add_assoc] using h1) (ih _ h2)
    exact this _ _ v1)
  have e := node_merge_honest hd W V hWs hVs C hC hL h K hh
  simp only [mergeNPC, mergeNP, hnode, nmergeNodeC]
  rw [hM1, hC1]
  rw [nodeVal_succ C h K hh]
  congr 1

theorem goC_spec (hd : 0 < d) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V) (hW : Bin W) (hV : Bin V)
    (B : ℕ) (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B)
    (t : ℕ) (ht : t < 2 ^ C.p) :
    ∀ n h, h + n = C.p + 1 →
      goC d W V B C t h (if 2 ^ h ∣ t + 1 then some (hnode d W V C h ((t + 1) / 2 ^ h - 1)) else none)
        ((slotsH d W V C t).drop h) = (slotsH d W V C (t + 1)).drop h
  | 0, h, hn => by
    rw [show h = C.p + 1 by omega, slotsH_drop_end, slotsH_drop_end]; cases (if 2 ^ (C.p + 1) ∣ t + 1 then _ else _) <;> rfl
  | n + 1, h, hn => by
    have hh : h ≤ C.p := by omega
    rw [slotsH_drop W V C t h hh, slotsH_drop W V C (t + 1) h hh]
    have ih := goC_spec hd W V hWs hVs hW hV B C hC hL hB t ht n (h + 1) (by omega)
    by_cases hdiv : 2 ^ h ∣ t + 1
    · obtain ⟨f1, f2⟩ := inc_facts t h hdiv
      rw [if_pos hdiv]
      by_cases hb : bit t h = true
      · obtain ⟨d1, d2, d3, d4⟩ := f1 hb
        rw [if_pos hb, d2]
        simp only [goC, Bool.false_eq_true, if_false]
        congr 1
        have hlt : h + 1 ≤ C.p := by
          by_contra hcon
          have hb' : t / 2 ^ h % 2 = 1 := (bit_def t h).1 hb
          have : 1 ≤ t / 2 ^ h := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hb'; simp at hb')
          have : 2 ^ h ≤ t := by rwa [Nat.le_div_iff_mul_le (by positivity), one_mul] at this
          have : 2 ^ C.p ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hm : mergeNPC d W V B C h ((t + 1) / 2 ^ (h + 1) - 1) (hnode d W V C h (t / 2 ^ h - 1))
            (hnode d W V C h ((t + 1) / 2 ^ h - 1)) = hnode d W V C (h + 1) ((t + 1) / 2 ^ (h + 1) - 1) := by
          rw [← d3, ← d4]; exact mergeNPC_honest hd W V hWs hVs hW hV B C hC hL hB h _ hlt
        rw [if_pos d1] at ih
        rw [hm]; exact ih
      · rw [Bool.not_eq_true] at hb
        obtain ⟨e1, e2⟩ := f2 hb
        rw [if_neg (by simp [hb]), e2, if_pos rfl]
        simp only [goC]
        congr 1
        rw [if_neg e1] at ih
        exact ih
    · obtain ⟨e1, e2⟩ := noinc_facts t h hdiv
      rw [if_neg hdiv]
      have hbit : bit (t + 1) h = bit t h := by simp only [bit, e2]
      rw [hbit, e2]
      simp only [goC]
      congr 1
      rw [if_neg e1] at ih
      exact ih

/-- **The clamped update is the honest update on honest states.** -/
theorem updC_honest (hd : 0 < d) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V) (hW : Bin W) (hV : Bin V)
    (B : ℕ) (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B)
    (t : ℕ) (ht : t < 2 ^ C.p) :
    updC d W V B C t (slotsH d W V C t) = slotsH d W V C (t + 1) := by
  have := goC_spec hd W V hWs hVs hW hV B C hC hL hB t ht (C.p + 1) 0 (by omega)
  simp only [pow_zero, one_dvd, if_true, Nat.div_one, Nat.add_sub_cancel, List.drop_zero] at this
  unfold updC
  rw [leafNPC_honest hd W V hWs hVs hW hV B C hC hL hB t]
  exact this

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_ubits -/
section

/-! # Corollary 6.16, part 36: `Init`, `Update` and `Output` on strings -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS

section
variable (d w : ℕ) (C : RTC)

/-- The slot sizes are right. -/
def lenGood (S : List (Option NP)) : Bool :=
  decide (S.length = C.p + 1) &&
  (List.range (C.p + 1)).all (fun h => match S.getD h none with
    | none => true
    | some P => decide (P.y.length = C.width h) && decide (P.πs.length = (levsM d C h).length))

/-- **`Update`** on strings. -/
def updBits (W V : Mat) (B ℓ : ℕ) (st : List Bool) : List Bool :=
  if fmtOK d w C ℓ st && decide (decT C st < 2 ^ C.p) &&
      lenGood d C (updC d W V B C (decT C st) (decSlots d w C st)) then
    encS d w C ℓ (decT C st + 1) (updC d W V B C (decT C st) (decSlots d w C st))
  else st

/-- **`Output`** on strings. -/
def outBits (st : List Bool) : Option (List Bool) :=
  if decT C st = 2 ^ C.p then
    match (decSlots d w C st).getD C.p none with
    | some P => some P.y
    | none => none
  else none

end

section
variable {d w : ℕ} {C : RTC}

theorem nodeEnts_len' : ∀ (ss : List (Step × ℕ)) (πs : List LPf), πs.length = ss.length →
    (nodeEnts d ss πs).length = nodeSz d ss
  | [], [], _ => rfl
  | sm :: ss, π :: πs, h => by
    simp only [nodeEnts, List.zipWith_cons_cons, List.flatten_cons, List.length_append, stepEnts_len, nodeSz,
      List.map_cons, List.sum_cons]
    have := nodeEnts_len' ss πs (by simpa using h)
    simp only [nodeEnts, nodeSz] at this
    rw [this]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem encSlot_len' (h : ℕ) (P : Option NP)
    (hP : ∀ Q, P = some Q → Q.y.length = C.width h ∧ Q.πs.length = (levsM d C h).length) :
    (encSlot d w C h P).length = slotLen d w C h := by
  cases P with
  | none => simp [encSlot, slotLen]; ring
  | some Q =>
    obtain ⟨h1, h2⟩ := hP Q rfl
    simp [encSlot, slotLen, entsBits_len, nodeEnts_len' _ _ h2, h1]; ring

theorem encS_len' (ℓ t : ℕ) (S : List (Option NP)) (hS : lenGood d C S = true) (hℓ : offs d w C (C.p + 1) ≤ ℓ) :
    (encS d w C ℓ t S).length = ℓ := by
  simp only [lenGood, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hS
  have hb : (body d w C S).length = offs d w C (C.p + 1) - (C.p + 1) := by
    unfold body offs
    rw [List.length_flatten, List.map_map]
    simp only [Nat.add_sub_cancel_left]
    congr 1
    refine List.map_congr_left (fun h hh => ?_)
    rw [List.mem_range] at hh
    refine encSlot_len' h _ (fun Q hQ => ?_)
    have := hS.2 h hh
    rw [hQ] at this; simpa using this
  unfold encS
  simp only [List.length_append, List.length_replicate, Parse.bitsBE_len, hb]
  have : C.p + 1 ≤ offs d w C (C.p + 1) := by simp [offs]
  omega

/-- **`Update` preserves the state length.** -/
theorem updBits_len (W V : Mat) (B ℓ : ℕ) (st : List Bool) (hst : st.length = ℓ) :
    (updBits d w C W V B ℓ st).length = ℓ := by
  unfold updBits
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hf, _⟩, hg⟩ := h
    simp only [fmtOK, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact encS_len' _ _ _ hg hf.1.1.2
  · exact hst

theorem fmtOK_honest (hd : 0 < d) (hw : 1 ≤ w) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V)
    (hW : Bin W) (hV : Bin V) (B ℓ : ℕ) (hC : C.WF) (hL : C.size + 2 ≤ L0 d)
    (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B) (hBw : B < 2 ^ (w - 1)) (hℓ : offs d w C (C.p + 1) ≤ ℓ)
    (t : ℕ) (ht : t ≤ 2 ^ C.p) : fmtOK d w C ℓ (encS d w C ℓ t (slotsH d W V C t)) = true := by
  have := verBits_honest hd hw W V hWs hVs hW hV B ℓ hC hL hB hBw hℓ t ht
  simp only [verBits, Bool.and_eq_true] at this
  exact this.1.1.1

theorem good_honest (hd : 0 < d) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V)
    (hW : Bin W) (hV : Bin V) (B : ℕ) (hC : C.WF) (hL : C.size + 2 ≤ L0 d)
    (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B) (hBw : B < 2 ^ (w - 1)) (t : ℕ) (ht : t ≤ 2 ^ C.p) :
    ∀ h ≤ C.p, ∀ Q, (slotsH d W V C t).getD h none = some Q → GoodNP d w C h Q := by
  intro h hh Q hQ
  have hv := vslots_honest hd W V hWs hVs hW hV B C hC hL hB t ht
  obtain ⟨_, n1⟩ := (hv.2.2 h hh).2 Q hQ
  have hQ' : Q = hnode d W V C h (t / 2 ^ h - 1) := by
    simp only [slotsH, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show h < C.p + 1 by omega),
      Option.map_some, Option.getD_some] at hQ
    split_ifs at hQ; cases hQ; rfl
  subst hQ'
  obtain ⟨hy, hc⟩ := node_complete' hd W V hWs hVs hW hV B C h (t / 2 ^ h - 1) hC hL hh
    (hB.trans' (Nat.pow_le_pow_right (Nat.one_le_pow _ _ ((Sz_facts hd _).2.2.2.2.2)) (by omega)))
  have hval := hcan_valid W V B _ _ _ _ hc
  refine ⟨n1.1, hcan_canon W V _ _, fun v hv' => ?_⟩
  simp only [hnode] at hv' hval
  have key : ∀ (ss : List (Step × ℕ)) (πs : List LPf), List.Forall₂ (fun sm π => ValidP d B (sm.1.1 + sm.2) π) ss πs →
      ∀ v ∈ nodeEnts d ss πs, |v| ≤ B := by
    intro ss πs hf
    induction hf with
    | nil => intro v hv; simp [nodeEnts] at hv
    | cons hπ _ ih =>
      intro v hv
      simp only [nodeEnts, List.zipWith_cons_cons, List.flatten_cons, List.mem_append] at hv ih
      rcases hv with hv | hv
      · simp only [stepEnts, List.mem_append, List.mem_map, List.mem_range] at hv
        rcases hv with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
        · exact hπ.2.2.1 _ _ _ _ _
        · exact hπ.2.2.2 _ _ _
      · exact ih v hv
  have := key _ _ hval v hv'
  have : (B : ℤ) < 2 ^ (w - 1) := by exact_mod_cast hBw
  linarith

/-- **`Update` on honest strings.** -/
theorem updBits_honest (hd : 0 < d) (hw : 1 ≤ w) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V)
    (hW : Bin W) (hV : Bin V) (B ℓ : ℕ) (hC : C.WF) (hL : C.size + 2 ≤ L0 d)
    (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B) (hBw : B < 2 ^ (w - 1)) (hℓ : offs d w C (C.p + 1) ≤ ℓ)
    (t : ℕ) (ht : t < 2 ^ C.p) :
    updBits d w C W V B ℓ (encS d w C ℓ t (slotsH d W V C t)) = encS d w C ℓ (t + 1) (slotsH d W V C (t + 1)) := by
  have hg := good_honest hd W V hWs hVs hW hV B hC hL hB hBw t ht.le
  have hg1 := good_honest hd W V hWs hVs hW hV B hC hL hB hBw (t + 1) ht
  have hT : decT C (encS d w C ℓ t (slotsH d W V C t)) = t :=
    decT_encS ℓ t _ (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hS : decSlots d w C (encS d w C ℓ t (slotsH d W V C t)) = slotsH d W V C t :=
    decSlots_encS hd hw ℓ t _ (by simp [slotsH]) hg
  unfold updBits
  rw [hT, hS, updC_honest hd W V hWs hVs hW hV B C hC hL hB t ht,
    if_pos]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨fmtOK_honest hd hw W V hWs hVs hW hV B ℓ hC hL hB hBw hℓ t ht.le, ht⟩, ?_⟩
  simp only [lenGood, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨by simp [slotsH], fun h hh => ?_⟩
  rcases hQ : (slotsH d W V C (t + 1)).getD h none with _ | Q
  · rfl
  · obtain ⟨h1, h2, _⟩ := hg1 h (by omega) Q hQ
    simp [h1, h2.length_eq]

/-- **`Init`**: the all-zero state is the honest state at time `0`. -/
theorem init_honest (W V : Mat) (ℓ : ℕ) (hℓ : offs d w C (C.p + 1) ≤ ℓ) :
    encS d w C ℓ 0 (slotsH d W V C 0) = List.replicate ℓ false := by
  rw [slotsH_zero]
  unfold encS body
  have hx : ∀ h, h < C.p + 1 → encSlot d w C h ((List.replicate (C.p + 1) (none : Option NP)).getD h none) =
      List.replicate (slotLen d w C h) false := by
    intro h hh
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    simp only [encSlot, slotLen]
    rw [show 1 + C.width h + nodeSz d (levsM d C h) * w = (C.width h + nodeSz d (levsM d C h) * w) + 1 by ring,
      List.replicate_succ]
  have hbits : bitsBE (C.p + 1) 0 = List.replicate (C.p + 1) false := by
    have : ∀ n, bitsBE n 0 = List.replicate n false := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp [bitsBE, ih, List.replicate_succ]
    exact this _
  simp only
  rw [hbits]
  refine List.eq_replicate_iff.2 ⟨?_, ?_⟩
  · have := encS_len (d := d) (w := w) (C := C) ℓ 0 (List.replicate (C.p + 1) none)
      (fun h _ Q hQ => by rw [List.getD_eq_getElem?_getD] at hQ; simp at hQ) hℓ
    simpa [encS, body, hbits] using this
  · intro b hb
    simp only [List.mem_append, List.mem_replicate, List.mem_flatten, List.mem_map, List.mem_range] at hb
    rcases hb with (⟨_, rfl⟩ | ⟨l, ⟨h, hh, rfl⟩, hl⟩) | ⟨_, rfl⟩
    · rfl
    · rw [hx h hh, List.mem_replicate] at hl; exact hl.2
    · rfl

/-- **`Output`** on the honest final state. -/
theorem outBits_honest (hd : 0 < d) (hw : 1 ≤ w) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V)
    (hW : Bin W) (hV : Bin V) (B ℓ : ℕ) (hC : C.WF) (hL : C.size + 2 ≤ L0 d)
    (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B) (hBw : B < 2 ^ (w - 1)) :
    outBits d w C (encS d w C ℓ (2 ^ C.p) (slotsH d W V C (2 ^ C.p))) = some C.output := by
  have hg := good_honest hd W V hWs hVs hW hV B hC hL hB hBw (2 ^ C.p) le_rfl
  unfold outBits
  rw [decT_encS ℓ _ _ (Nat.pow_lt_pow_right (by norm_num) (by omega)), if_pos rfl,
    decSlots_encS hd hw ℓ _ _ (by simp [slotsH]) hg, slotsH_root]
  simp only [hnode_root]

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_size -/
section

/-! # Corollary 6.16, part 37: a state length bound over admissible circuits -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS

section
variable {d : ℕ}

theorem stepSz_mono {g g' : ℕ} (h : g ≤ g') : stepSz d g ≤ stepSz d g' := by
  unfold stepSz nT nLc rowsG; gcongr

theorem circLayers_len (D : Circuit) : (circLayers D).length = D.gates.length + 1 := by
  simp [circLayers, gateLayers]

theorem lev_len (C : RTC) (hC : C.WF) (k : ℕ) (hk : k ≤ C.p) : (lev d C k).length ≤ C.size + 2 := by
  unfold lev
  split_ifs with h0
  · simp only [List.length_map, circLayers_len]
    have : C.leaf.size ≤ C.size := by simp [RTC.size]
    simp only [Circuit.size] at this; omega
  · simp only [List.length_cons, List.length_map, circLayers_len]
    have := combAt_size C hC k (by omega) hk
    simp only [Circuit.size] at this; omega

theorem levsM_steps (C : RTC) (h : ℕ) : ∀ sm ∈ levsM d C h, gOf sm ≤ h + 1 := by
  intro ⟨s, m⟩ hsm
  obtain ⟨k, hk, hm, hs⟩ := mem_levsM C h s m hsm
  have ha : s.1 ≤ 1 := by
    simp only [lev] at hs; split_ifs at hs
    · simp only [List.mem_map] at hs; obtain ⟨l, _, rfl⟩ := hs; simp
    · simp only [List.mem_cons, List.mem_map] at hs; rcases hs with rfl | ⟨l, _, rfl⟩ <;> simp
  show s.1 + m ≤ h + 1; omega

theorem levsM_len (C : RTC) (hC : C.WF) (h : ℕ) (hh : h ≤ C.p) : (levsM d C h).length ≤ (h + 1) * (C.size + 2) := by
  unfold levsM
  rw [List.length_flatMap]
  calc ((List.range (h + 1)).map (fun k => ((lev d C k).map (fun s => (s, h - k))).length)).sum
      ≤ ((List.range (h + 1)).map (fun _ => C.size + 2)).sum := by
        apply List.sum_le_sum; intro k hk; rw [List.mem_range] at hk; simp only [List.length_map]
        exact lev_len C hC k (by omega)
    _ = (h + 1) * (C.size + 2) := by simp

theorem nodeSz_le (C : RTC) (hC : C.WF) (h : ℕ) (hh : h ≤ C.p) :
    nodeSz d (levsM d C h) ≤ (h + 1) * (C.size + 2) * stepSz d (h + 1) := by
  unfold nodeSz
  calc ((levsM d C h).map (fun sm => stepSz d (sm.1.1 + sm.2))).sum ≤ ((levsM d C h).map (fun _ => stepSz d (h + 1))).sum := by
        apply List.sum_le_sum; intro sm hsm; exact stepSz_mono (levsM_steps C h sm hsm)
    _ = (levsM d C h).length * stepSz d (h + 1) := by simp
    _ ≤ (h + 1) * (C.size + 2) * stepSz d (h + 1) := Nat.mul_le_mul_right _ (levsM_len C hC h hh)

theorem width_le (C : RTC) (hC : C.WF) (h : ℕ) (hh : h ≤ C.p) : C.width h ≤ C.size := by
  unfold RTC.width
  split_ifs with h0
  · have := outs_len_le C.leaf hC.2.1
    have : C.leaf.size ≤ C.size := by simp [RTC.size]
    simp only [Circuit.size] at *; omega
  · have := outs_len_le (C.combAt h) (hC.2.2.2 h (by omega) hh).1
    have := combAt_size C hC h (by omega) hh
    simp only [Circuit.size] at *; omega

/-- The state length bound. -/
def ellB (d' w lam N : ℕ) : ℕ := (lam + 1) * (2 + N + (lam + 1) * (N + 2) * stepSz d' (lam + 1) * w)

theorem offs_le (w lam N : ℕ) (C : RTC) (hC : C.WF) (hp : C.p ≤ lam) (hN : C.size ≤ N) :
    offs d w C (C.p + 1) ≤ ellB d w lam N := by
  unfold offs ellB
  have hs : ∀ h ∈ List.range (C.p + 1), slotLen d w C h ≤ 1 + N + (lam + 1) * (N + 2) * stepSz d (lam + 1) * w := by
    intro h hh; rw [List.mem_range] at hh
    unfold slotLen
    have h1 := width_le C hC h (by omega)
    have h2 := nodeSz_le (d := d) C hC h (by omega)
    have h3 : (h + 1) * (C.size + 2) * stepSz d (h + 1) ≤ (lam + 1) * (N + 2) * stepSz d (lam + 1) := by
      gcongr <;> try omega
      exact stepSz_mono (by omega)
    have := Nat.mul_le_mul_right w (h2.trans h3)
    omega
  have := List.sum_le_sum hs
  simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul] at this
  calc C.p + 1 + ((List.range (C.p + 1)).map (slotLen d w C)).sum
      ≤ (C.p + 1) + (C.p + 1) * (1 + N + (lam + 1) * (N + 2) * stepSz d (lam + 1) * w) := by
        have := List.sum_le_sum hs
        simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul] at this
        omega
    _ = (C.p + 1) * (2 + N + (lam + 1) * (N + 2) * stepSz d (lam + 1) * w) := by ring
    _ ≤ (lam + 1) * (2 + N + (lam + 1) * (N + 2) * stepSz d (lam + 1) * w) := Nat.mul_le_mul_right _ (by omega)

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_sch -/
section

/-! # Corollary 6.16, part 38: the scheme -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

/-! ### Recovering a circuit from its representation -/

def gUnrep (tr : ℕ × ℕ × ℕ) : Gate :=
  if tr.1 = 0 then .const (tr.2.1 = 1) else if tr.1 = 1 then .not tr.2.1 else if tr.1 = 2 then .and tr.2.1 tr.2.2
  else .or tr.2.1 tr.2.2

theorem gUnrep_rep (g : Gate) : gUnrep (gRep g) = g := by
  cases g with
  | const b => cases b <;> simp [gUnrep, gRep]
  | not i => simp [gUnrep, gRep]
  | and i j => simp [gUnrep, gRep]
  | or i j => simp [gUnrep, gRep]

def cUnrep (cr : CR) : Circuit := ⟨cr.1, cr.2.1.map gUnrep, cr.2.2⟩

theorem cUnrep_rep (D : Circuit) : cUnrep (cRep D) = D := by
  simp [cUnrep, cRep, List.map_map, Function.comp_def, gUnrep_rep]

def rtcOf (rr : RR) : RTC := ⟨rr.1, cUnrep rr.2.1, rr.2.2.map cUnrep⟩

theorem rtcOf_parse (C : RTC) : rtcOf (parseR C.enc) = C := by
  have := parseR_enc C []
  rw [List.append_nil] at this
  rw [this]
  simp [rtcOf, rRep, cUnrep_rep, List.map_map, Function.comp_def]

/-! ### Parameters, crs and setup -/

section
variable (a b : ℕ)

def dS (lam N : ℕ) : ℕ := dP a b (lam + 1) N
def BS (lam N : ℕ) : ℕ := BP a b (lam + 1) N
def wS (lam N : ℕ) : ℕ := Nat.size (BS a b lam N) + 2
def ℓS (lam N : ℕ) : ℕ := ellB (dS a b lam N) (wS a b lam N) (lam + 1) N
def nS (lam N : ℕ) : ℕ := nP a b (lam + 1) N
def lqS (lam N : ℕ) : ℕ := lqP a b (lam + 1) N
def mS (lam N : ℕ) : ℕ := mC (dS a b lam N)
/-- The number of coins of `Setup` that are used: `W'` and `V'`, `lq` bits per entry. -/
def KS (lam N : ℕ) : ℕ := 2 * nS a b lam N * mS a b lam N * lqS a b lam N

/-- `(λ, N)` from a common reference string (both written in unary). -/
def crsLN (crs : List Bool) : ℕ × ℕ := ((pBits crs).length, (pBits (crs.drop (pLen crs))).length)
def crsBits (crs : List Bool) : List Bool := crs.drop (pLen crs + pLen (crs.drop (pLen crs)))

theorem qS_pos (lam N : ℕ) : 0 < 2 ^ lqS a b lam N := Nat.two_pow_pos _

/-- The matrix `W' ∈ ℤ_q^{n×m}` stored in the crs bits from offset `off`. -/
def crsQ (off : ℕ) (crs : List Bool) :
    Fin (nS a b (crsLN crs).1 (crsLN crs).2) → Fin (mS a b (crsLN crs).1 (crsLN crs).2) →
      Fin (2 ^ lqS a b (crsLN crs).1 (crsLN crs).2) :=
  matOfCoins _ _ _ (lqS a b (crsLN crs).1 (crsLN crs).2) (qS_pos a b _ _) ((crsBits crs).drop off)

/-- The binary matrix `G⁻¹(W')`, read bit by bit (`crsM_eq`). -/
def crsM (off : ℕ) (crs : List Bool) : Mat := fun ρ c =>
  if ρ < dS a b (crsLN crs).1 (crsLN crs).2 ∧ c < mS a b (crsLN crs).1 (crsLN crs).2 then
    (if (crsBits crs).getD (off + ((ρ / lqS a b (crsLN crs).1 (crsLN crs).2) * mS a b (crsLN crs).1 (crsLN crs).2 + c) *
        lqS a b (crsLN crs).1 (crsLN crs).2 + (lqS a b (crsLN crs).1 (crsLN crs).2 - 1 - ρ % lqS a b (crsLN crs).1 (crsLN crs).2))
        false then 1 else 0)
  else 0

/-- The offset of `V'`. -/
def offV (lam N : ℕ) : ℕ := nS a b lam N * mS a b lam N * lqS a b lam N

def crsW (crs : List Bool) : Mat := crsM a b 0 crs
def crsV (crs : List Bool) : Mat := crsM a b (offV a b (crsLN crs).1 (crsLN crs).2) crs

end

section
variable {a b : ℕ}

theorem crsM_bin (off : ℕ) (crs : List Bool) : Bin (crsM a b off crs) := by
  intro i j; simp only [crsM]; split_ifs <;> simp

theorem dS_eq (lam N : ℕ) : dS a b lam N = nS a b lam N * lqS a b lam N := rfl

theorem lqS_pos (lam N : ℕ) : 0 < lqS a b lam N := by
  unfold lqS lqP tP; positivity

theorem crsM_sup (off : ℕ) (crs : List Bool) :
    Sup (dS a b (crsLN crs).1 (crsLN crs).2) (mC (dS a b (crsLN crs).1 (crsLN crs).2)) (crsM a b off crs) := by
  intro i j h
  have h1 : ¬(i < dS a b (crsLN crs).1 (crsLN crs).2 ∧ j < mS a b (crsLN crs).1 (crsLN crs).2) := by
    unfold mS; omega
  simp only [crsM]; simp [h1]

theorem getD_valBE (l : List Bool) (j : ℕ) (hj : j < l.length) :
    l.getD (l.length - 1 - j) false = decide (valBE l / 2 ^ j % 2 = 1) := by
  have e : bitsBE l.length (valBE l) = l := bitsBE_valBE' l
  calc l.getD (l.length - 1 - j) false = (bitsBE l.length (valBE l)).getD (l.length - 1 - j) false := by rw [e]
    _ = _ := by rw [bitsBE_getD _ _ _ (by omega), show l.length - 1 - (l.length - 1 - j) = j by omega]

/-- On full-length bits, the matrix is `G⁻¹(W')` for the stored `W'`. -/
theorem crsM_eq (off : ℕ) (crs : List Bool)
    (hlen : off + nS a b (crsLN crs).1 (crsLN crs).2 * mS a b (crsLN crs).1 (crsLN crs).2 *
      lqS a b (crsLN crs).1 (crsLN crs).2 ≤ (crsBits crs).length) :
    crsM a b off crs = gInv (lqS a b (crsLN crs).1 (crsLN crs).2) (crsQ a b off crs) := by
  set n := nS a b (crsLN crs).1 (crsLN crs).2
  set m := mS a b (crsLN crs).1 (crsLN crs).2
  set k := lqS a b (crsLN crs).1 (crsLN crs).2
  have hk : 0 < k := lqS_pos _ _
  funext ρ c
  simp only [crsM, gInv, crsQ, matOfCoins]
  have hd : dS a b (crsLN crs).1 (crsLN crs).2 = n * k := rfl
  rw [hd]
  by_cases h : ρ / k < n ∧ c < m
  · have hρ : ρ < n * k := by
      have := h.1; rw [Nat.div_lt_iff_lt_mul hk] at this; exact this
    rw [if_pos ⟨hρ, h.2⟩, dif_pos h]
    set blk := (((crsBits crs).drop off).drop ((ρ / k * m + c) * k)).take k with hblk
    have hpos : (ρ / k * m + c) * k + k ≤ n * m * k := by
      have : ρ / k * m + c + 1 ≤ n * m := by nlinarith [h.1, h.2]
      nlinarith
    have hbl : blk.length = k := by
      simp only [hblk, List.length_take, List.length_drop]; omega
    have hlt : valBE blk < 2 ^ k := by rw [← hbl]; exact valBE_lt' _
    rw [Nat.mod_eq_of_lt hlt]
    have hg := getD_valBE blk (ρ % k) (by rw [hbl]; exact Nat.mod_lt _ hk)
    rw [hbl] at hg
    have hget : (crsBits crs).getD (off + (ρ / k * m + c) * k + (k - 1 - ρ % k)) false =
        blk.getD (k - 1 - ρ % k) false := by
      simp only [hblk, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
      rw [if_pos (by have := Nat.mod_lt ρ hk; omega)]
      congr 2; ring
    rw [hget, hg]
    rcases Nat.mod_two_eq_zero_or_one (valBE blk / 2 ^ (ρ % k)) with h2 | h2
    · rw [show decide (valBE blk / 2 ^ (ρ % k) % 2 = 1) = false by simp [h2]]
      simp only [Bool.false_eq_true, if_false]; exact_mod_cast h2.symm
    · rw [show decide (valBE blk / 2 ^ (ρ % k) % 2 = 1) = true by simp [h2]]
      simp only [if_true]; exact_mod_cast h2.symm
  · rw [dif_neg h, if_neg]
    rintro ⟨h1, h2⟩
    exact h ⟨(Nat.div_lt_iff_lt_mul hk).2 h1, h2⟩

theorem crsLN_hdr (lam N : ℕ) (r : List Bool) : crsLN (encStr (unary lam) ++ encStr (unary N) ++ r) = (lam, N) := by
  unfold crsLN
  rw [List.append_assoc, pBits_enc, drop_enc, pBits_enc]
  simp [unary]

theorem crsBits_hdr (lam N : ℕ) (r : List Bool) : crsBits (encStr (unary lam) ++ encStr (unary N) ++ r) = r := by
  unfold crsBits
  rw [List.append_assoc, ← List.drop_drop, drop_enc, drop_enc]

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_tab -/
section

/-! # Corollary 6.16, part 41: flat tables on the box, and the digest fold -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS.U6P

section
variable (d : ℕ)

def idx5 (r μ ν i j : ℕ) : ℕ := (((r * d + μ) * d + ν) * d + i) * d + j
def E5 : ℕ := d * d * d * d * d * d

/-- The flat list of a table family on the box `r < d², μ, ν, i, j < d`. -/
def flat3 (F : ℕ → ℕ → ℕ → Mat) : List ℤ :=
  (List.range (E5 d)).map (fun k => F (k / d / d / d / d) (k / d / d / d % d) (k / d / d % d) (k / d % d) (k % d))

/-- The table family read back from a flat list (zero off the box). -/
def unflat3 (T : List ℤ) : ℕ → ℕ → ℕ → Mat := fun r μ ν i j =>
  if r < d * d ∧ μ < d ∧ ν < d ∧ i < d ∧ j < d then T.getD (idx5 d r μ ν i j) 0 else 0

/-- Agreement on the box. -/
def Box3 (F G : ℕ → ℕ → ℕ → Mat) : Prop :=
  ∀ r < d * d, ∀ μ < d, ∀ ν < d, ∀ i < d, ∀ j < d, F r μ ν i j = G r μ ν i j

/-- **The digest fold**: `hQ` level by level, each level clamped. -/
def qFold (W V : Mat) (B a : ℕ) (τ : ℕ → Term) (K m : ℕ) : List ℤ :=
  (List.range m).foldl (fun T _ => clampL (E5 d) B (flat3 d (dmergeQ d W V (unflat3 d T))))
    (clampL (E5 d) B (flat3 d (baseQ d W V a τ K)))

end

section
variable {d : ℕ}

theorem idx5_lt {r μ ν i j : ℕ} (hr : r < d * d) (hμ : μ < d) (hν : ν < d) (hi : i < d) (hj : j < d) :
    idx5 d r μ ν i j < E5 d :=
  enc_lt (enc_lt (enc_lt (enc_lt hr hμ) hν) hi) hj

theorem dec5 (hd : 0 < d) {k : ℕ} (hk : k < E5 d) :
    k / d / d / d / d < d * d ∧ k / d / d / d % d < d ∧ k / d / d % d < d ∧ k / d % d < d ∧ k % d < d := by
  refine ⟨?_, Nat.mod_lt _ hd, Nat.mod_lt _ hd, Nat.mod_lt _ hd, Nat.mod_lt _ hd⟩
  unfold E5 at hk
  repeat rw [Nat.div_lt_iff_lt_mul hd]
  simpa [mul_assoc, mul_comm, mul_left_comm] using hk

theorem idx5_dec (hd : 0 < d) (k : ℕ) :
    idx5 d (k / d / d / d / d) (k / d / d / d % d) (k / d / d % d) (k / d % d) (k % d) = k := by
  unfold idx5
  rw [Nat.div_add_mod' (k / d / d / d) d, Nat.div_add_mod' (k / d / d) d, Nat.div_add_mod' (k / d) d,
    Nat.div_add_mod' k d]

theorem flat3_len (F : ℕ → ℕ → ℕ → Mat) : (flat3 d F).length = E5 d := by simp [flat3]

theorem unflat_flat (hd : 0 < d) (F : ℕ → ℕ → ℕ → Mat) : Box3 d (unflat3 d (flat3 d F)) F := by
  intro r hr μ hμ ν hν i hi j hj
  have hk := idx5_lt hr hμ hν hi hj
  simp only [unflat3, if_pos (show r < d * d ∧ μ < d ∧ ν < d ∧ i < d ∧ j < d from ⟨hr, hμ, hν, hi, hj⟩)]
  rw [List.getD_eq_getElem _ _ (by rw [flat3_len]; exact hk)]
  simp only [flat3, List.getElem_map, List.getElem_range, idx5]
  simp only [idx_div hj, idx_mod hj, idx_div hi, idx_mod hi, idx_div hν, idx_mod hν, idx_div hμ, idx_mod hμ]

theorem flat3_congr (hd : 0 < d) {F G : ℕ → ℕ → ℕ → Mat} (h : Box3 d F G) : flat3 d F = flat3 d G := by
  unfold flat3
  refine List.map_congr_left (fun k hk => ?_)
  rw [List.mem_range] at hk
  obtain ⟨a1, a2, a3, a4, a5⟩ := dec5 hd hk
  exact h _ a1 _ a2 _ a3 _ a4 _ a5

theorem box3_symm {F G : ℕ → ℕ → ℕ → Mat} (h : Box3 d F G) : Box3 d G F :=
  fun r hr μ hμ ν hν i hi j hj => (h r hr μ hμ ν hν i hi j hj).symm

theorem box3_trans {F G H : ℕ → ℕ → ℕ → Mat} (h1 : Box3 d F G) (h2 : Box3 d G H) : Box3 d F H :=
  fun r hr μ hμ ν hν i hi j hj => (h1 r hr μ hμ ν hν i hi j hj).trans (h2 r hr μ hμ ν hν i hi j hj)

/-- `DMerge` reads its input only on the box. -/
theorem dmergeQ_box (W V : Mat) {Q Q' : ℕ → ℕ → ℕ → Mat} (h : Box3 d Q Q') :
    Box3 d (dmergeQ d W V Q) (dmergeQ d W V Q') := by
  intro r _ μ _ ν _ i _ j hj
  have hev : ∀ r' < d * d, ∀ (M : Mat) (l : ℕ), l < d → ev d (Q r') M l j = ev d (Q' r') M l j := by
    intro r' hr' M l hl
    simp only [ev, Finset.sum_apply, sm]
    refine sum_congr rfl (fun μ' hμ' => sum_congr rfl (fun ν' hν' => ?_))
    rw [h r' hr' μ' (mem_range.1 hμ') ν' (mem_range.1 hν') l hl j hj]
  simp only [dmergeQ, Finset.sum_apply, sm, mm]
  refine sum_congr rfl (fun b _ => sum_congr rfl (fun r' hr' => ?_))
  congr 1
  refine sum_congr rfl (fun l hl => ?_)
  rw [hev r' (mem_range.1 hr') _ l (mem_range.1 hl)]

theorem clamp_flat3 (hd : 0 < d) (B : ℕ) (F : ℕ → ℕ → ℕ → Mat)
    (hB : ∀ r < d * d, ∀ μ < d, ∀ ν < d, ∀ i < d, ∀ j < d, (F r μ ν i j).natAbs ≤ B) :
    clampL (E5 d) B (flat3 d F) = flat3 d F := by
  refine clampL_eq _ _ _ (flat3_len F) (fun x hx => ?_)
  simp only [flat3, List.mem_map, List.mem_range] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  obtain ⟨a1, a2, a3, a4, a5⟩ := dec5 hd hk
  exact hB _ a1 _ a2 _ a3 _ a4 _ a5

/-- **The digest fold computes `hQ`** when every level is bounded by `B` on the box. -/
theorem qFold_eq (hd : 0 < d) (W V : Mat) (B a : ℕ) (τ : ℕ → Term) (K : ℕ) :
    ∀ m, (∀ k ≤ m, ∀ r < d * d, ∀ μ < d, ∀ ν < d, ∀ i < d, ∀ j < d, (hQ d W V a τ K k r μ ν i j).natAbs ≤ B) →
      qFold d W V B a τ K m = flat3 d (hQ d W V a τ K m)
  | 0, hB => by
    simp only [qFold, List.range_zero, List.foldl_nil, hQ]
    exact clamp_flat3 hd B _ (hB 0 le_rfl)
  | m + 1, hB => by
    have ih := qFold_eq hd W V B a τ K m (fun k hk => hB k (by omega))
    unfold qFold at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      flat3_congr hd (dmergeQ_box W V (unflat_flat hd _))]
    exact clamp_flat3 hd B _ (hB (m + 1) le_rfl)

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_ictab -/
section

/-! # Corollary 6.16, part 42: the commitment tables `cU`, `cP` as a clamped fold -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS.U6P

section
variable (d p : ℕ)

def cuIdx (s c i j : ℕ) : ℕ := ((s * (p + 1) + c) * d + i) * d + j
def EU : ℕ := 2 * (p + 1) * d * d

def cuFlat (U P : ℕ → Mat) : List ℤ :=
  (List.range (EU d p)).map (fun k =>
    if k / d / d / (p + 1) = 0 then U (k / d / d % (p + 1)) (k / d % d) (k % d)
    else P (k / d / d % (p + 1)) (k / d % d) (k % d))

def cuRd (s : ℕ) (T : List ℤ) (c : ℕ) : Mat := fun i j =>
  if c < p + 1 ∧ i < d ∧ j < d then T.getD (cuIdx d p s c i j) 0 else 0

/-- **The commitment-table fold** (`h` levels). -/
def cuFold (W : Mat) (B h : ℕ) : List ℤ :=
  (List.range h).foldl (fun T l => clampL (EU d p) B
      (cuFlat d p (fun c => node d W (cuRd d p 0 T c) (cuRd d p 0 T c))
        (fun c => if p - c = l then node d W 0 (cuRd d p 0 T c) else node d W (cuRd d p 1 T c) (cuRd d p 1 T c))))
    (clampL (EU d p) B (cuFlat d p (fun c => bcom d W (unit c)) (fun _ => 0)))

def Box2 (A A' : Mat) : Prop := ∀ i < d, ∀ j < d, A i j = A' i j

end

section
variable {d p : ℕ}

theorem cuFlat_len (U P : ℕ → Mat) : (cuFlat d p U P).length = EU d p := by simp [cuFlat]

theorem cuIdx_lt {s c i j : ℕ} (hs : s < 2) (hc : c < p + 1) (hi : i < d) (hj : j < d) : cuIdx d p s c i j < EU d p := by
  have := enc_lt (enc_lt (enc_lt hs hc) hi) hj
  unfold cuIdx EU; simpa [mul_assoc] using this

theorem cuRd_flat (hd : 0 < d) (U P : ℕ → Mat) (c : ℕ) (hc : c < p + 1) :
    Box2 d (cuRd d p 0 (cuFlat d p U P) c) (U c) ∧ Box2 d (cuRd d p 1 (cuFlat d p U P) c) (P c) := by
  constructor <;> intro i hi j hj <;>
  · simp only [cuRd, if_pos (show c < p + 1 ∧ i < d ∧ j < d from ⟨hc, hi, hj⟩)]
    rw [List.getD_eq_getElem _ _ (by rw [cuFlat_len]; exact cuIdx_lt (by norm_num) hc hi hj)]
    simp only [cuFlat, List.getElem_map, List.getElem_range, cuIdx]
    simp only [idx_div hj, idx_mod hj, idx_div hi, idx_mod hi, idx_div hc, idx_mod hc]
    simp

theorem cuFlat_congr (hd : 0 < d) {U U' P P' : ℕ → Mat} (hU : ∀ c < p + 1, Box2 d (U c) (U' c))
    (hP : ∀ c < p + 1, Box2 d (P c) (P' c)) : cuFlat d p U P = cuFlat d p U' P' := by
  unfold cuFlat
  refine List.map_congr_left (fun k _ => ?_)
  have hc := Nat.mod_lt (k / d / d) (show 0 < p + 1 by omega)
  split_ifs
  · exact hU _ hc _ (Nat.mod_lt _ hd) _ (Nat.mod_lt _ hd)
  · exact hP _ hc _ (Nat.mod_lt _ hd) _ (Nat.mod_lt _ hd)

/-- `Node` reads its arguments only on the box. -/
theorem node_box (hd : 0 < d) (W : Mat) {A A' B B' : Mat} (hA : Box2 d A A') (hB : Box2 d B B') :
    node d W A B = node d W A' B' := by
  unfold node
  refine bcom_congr hd W _ _ (fun l hl => ?_)
  simp only [vecM, hst]
  have hm := Nat.mod_lt l hd
  have hl2 : l / d < 2 * d := by
    rw [Nat.div_lt_iff_lt_mul hd]; unfold L0 at hl; nlinarith
  split_ifs with h
  · exact hA _ hm _ h
  · exact hB _ hm _ (by omega)

theorem box2_refl (A : Mat) : Box2 d A A := fun _ _ _ _ => rfl

/-- A global entry bound for `Node`. -/
theorem node_bound (hd : 0 < d) (W : Mat) (hW : Bin W) (A B : Mat) (X : ℕ) (hA : ∀ i j, |A i j| ≤ X)
    (hB : ∀ i j, |B i j| ≤ X) : ∀ i j, |node d W A B i j| ≤ (L0 d * X : ℕ) := by
  intro i j
  unfold node
  rw [bcom_apply hd]
  split_ifs
  · calc |∑ l ∈ range (L0 d), W i (l * d + j) * vecM d (hst d A B) l|
        ≤ ∑ l ∈ range (L0 d), |W i (l * d + j) * vecM d (hst d A B) l| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ range (L0 d), (X : ℤ) := by
          refine sum_le_sum (fun l _ => ?_)
          rw [abs_mul]
          have h1 : |W i (l * d + j)| ≤ 1 := by rcases hW i (l * d + j) with h | h <;> simp [h]
          have h2 : |vecM d (hst d A B) l| ≤ X := by
            simp only [vecM, hst]; split_ifs
            · exact hA _ _
            · exact hB _ _
          calc |W i (l * d + j)| * |vecM d (hst d A B) l| ≤ 1 * X := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
            _ = X := one_mul _
      _ = ((L0 d * X : ℕ) : ℤ) := by simp
  · simp; positivity

theorem cU_bound (hd : 0 < d) (W : Mat) (hW : Bin W) : ∀ h c i j, |cU d W h c i j| ≤ (L0 d ^ (h + 1) : ℕ)
  | 0, c, i, j => by
    have := node_bound hd W hW 0 0 0 (by simp) (by simp)
    simp only [cU]
    rw [bcom_apply hd]
    split_ifs
    · calc |∑ l ∈ range (L0 d), W i (l * d + j) * unit c l| ≤ ∑ l ∈ range (L0 d), |W i (l * d + j) * unit c l| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ l ∈ range (L0 d), (1 : ℤ) := by
            refine sum_le_sum (fun l _ => ?_)
            rw [abs_mul]
            have h1 : |W i (l * d + j)| ≤ 1 := by rcases hW i (l * d + j) with h | h <;> simp [h]
            have h2 : |unit c l| ≤ 1 := by simp only [unit]; split_ifs <;> simp
            nlinarith [abs_nonneg (W i (l * d + j)), abs_nonneg (unit c l)]
        _ = ((L0 d ^ (0 + 1) : ℕ) : ℤ) := by simp
    · simp
  | h + 1, c, i, j => by
    simp only [cU]
    have := node_bound hd W hW _ _ _ (cU_bound hd W hW h c) (cU_bound hd W hW h c) i j
    rw [pow_succ]; push_cast at this ⊢; linarith [show (L0 d : ℤ) ^ (h + 1) * L0 d = L0 d * L0 d ^ (h + 1) by ring]

theorem cP_bound (hd : 0 < d) (W : Mat) (hW : Bin W) (p : ℕ) : ∀ h c i j, |cP d W p h c i j| ≤ (L0 d ^ (h + 1) : ℕ)
  | 0, c, i, j => by simp [cP]
  | h + 1, c, i, j => by
    simp only [cP]
    have hL : (L0 d ^ (h + 1) : ℕ) ≤ L0 d ^ (h + 1) := le_rfl
    split_ifs
    · have := node_bound hd W hW 0 _ (L0 d ^ (h + 1)) (by intro i j; simp) (cU_bound hd W hW h c) i j
      rw [pow_succ]; push_cast at this ⊢; linarith [show (L0 d : ℤ) ^ (h + 1) * L0 d = L0 d * L0 d ^ (h + 1) by ring]
    · have := node_bound hd W hW _ _ _ (cP_bound hd W hW p h c) (cP_bound hd W hW p h c) i j
      rw [pow_succ]; push_cast at this ⊢; linarith [show (L0 d : ℤ) ^ (h + 1) * L0 d = L0 d * L0 d ^ (h + 1) by ring]

theorem clamp_cuFlat (B : ℕ) (U P : ℕ → Mat) (hU : ∀ c i j, (U c i j).natAbs ≤ B)
    (hP : ∀ c i j, (P c i j).natAbs ≤ B) : clampL (EU d p) B (cuFlat d p U P) = cuFlat d p U P := by
  refine clampL_eq _ _ _ (cuFlat_len U P) (fun x hx => ?_)
  simp only [cuFlat, List.mem_map] at hx
  obtain ⟨k, _, rfl⟩ := hx
  split_ifs
  · exact hU _ _ _
  · exact hP _ _ _

/-- **The commitment-table fold computes `cU` and `cP`**, when `L0^(h+1) ≤ B`. -/
theorem cuFold_eq (hd : 0 < d) (W : Mat) (hW : Bin W) (B : ℕ) :
    ∀ h, L0 d ^ (h + 1) ≤ B → cuFold d p W B h = cuFlat d p (cU d W h) (cP d W p h)
  | 0, hB => by
    simp only [cuFold, List.range_zero, List.foldl_nil]
    have e : cuFlat d p (fun c => bcom d W (unit c)) (fun _ => 0) = cuFlat d p (cU d W 0) (cP d W p 0) := by
      unfold cuFlat; simp [cU, cP]
    rw [e]
    refine clamp_cuFlat B _ _ (fun c i j => ?_) (fun c i j => ?_)
    · have := cU_bound hd W hW 0 c i j; zify; omega
    · have := cP_bound hd W hW p 0 c i j; zify; omega
  | h + 1, hB => by
    have hB' : L0 d ^ (h + 1) ≤ B := le_trans (Nat.pow_le_pow_right (L0_pos hd) (by omega)) hB
    have ih := cuFold_eq hd W hW B h hB'
    unfold cuFold at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    have hr := cuRd_flat (p := p) hd (cU d W h) (cP d W p h)
    rw [cuFlat_congr hd (U' := cU d W (h + 1)) (P' := cP d W p (h + 1))
      (fun c hc => by
        rw [show cU d W (h + 1) c = node d W (cU d W h c) (cU d W h c) from rfl,
          node_box hd W (hr c hc).1 (hr c hc).1]; exact box2_refl _)
      (fun c hc => by
        simp only [cP]
        split_ifs
        · rw [node_box hd W (box2_refl 0) (hr c hc).1]; exact box2_refl _
        · rw [node_box hd W (hr c hc).2 (hr c hc).2]; exact box2_refl _)]
    refine clamp_cuFlat B _ _ (fun c i j => ?_) (fun c i j => ?_)
    · have := cU_bound hd W hW (h + 1) c i j; zify; omega
    · have := cP_bound hd W hW p (h + 1) c i j; zify; omega

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_vt -/
section

/-! # Corollary 6.16, part 43: the verifier on tables and a flat accessor -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS.U6P

abbrev dLP : LPf := ⟨fun _ _ _ => 0, fun _ => 0⟩
abbrev dSM : Step × ℕ := ((0, []), 0)

section
variable (d w : ℕ) (C : RTC)

def preSz (ss : List (Step × ℕ)) (i : ℕ) : ℕ := ((ss.take i).map (fun sm => stepSz d (sm.1.1 + sm.2))).sum

/-- The entry of a state at bit offset `o`. -/
def accE (st : List Bool) (o : ℕ) : ℤ := decI w ((st.drop o).take w)

/-- The bit offset of step `i` of slot `h`. -/
def stepOff (h i : ℕ) : ℕ := offs d w C h + 1 + C.width h + preSz d (levsM d C h) i * w

/-- **The flat accessor**: the stored layer proof of step `i` of slot `h`, read from the state. -/
def πA (st : List Bool) (h i : ℕ) : LPf :=
  ⟨fun r μ ν ρ j => if r < d * d ∧ μ < d ∧ ν < d ∧ ρ < rowsG d (gOf ((levsM d C h).getD i dSM)) ∧ j < d then
      accE w st (stepOff d w C h i + ((((r * d + μ) * d + ν) * rowsG d (gOf ((levsM d C h).getD i dSM)) + ρ) * d + j) * w)
    else 0,
   fun r ρ j => if r < d * d ∧ ρ < rowsG d (gOf ((levsM d C h).getD i dSM)) ∧ j < d then
      accE w st (stepOff d w C h i + (nT d (gOf ((levsM d C h).getD i dSM)) +
        (r * rowsG d (gOf ((levsM d C h).getD i dSM)) + ρ) * d + j) * w)
    else 0⟩

end

section
variable (d : ℕ)

def cinF (W V C0 : Mat) (ss : List (Step × ℕ)) (πf : ℕ → LPf) (i : ℕ) : Mat :=
  if i = 0 then C0 else unvec d (derY d W V (gOf (ss.getD (i - 1) dSM)) (πf (i - 1)).L)

/-- The chain check on a proof function. -/
def chainBf (W V : Mat) (B : ℕ) (C0 : Mat) (Qs : ℕ → ℕ → ℕ → ℕ → Mat) (ss : List (Step × ℕ)) (πf : ℕ → LPf)
    (Cout : Mat) : Bool :=
  (List.range ss.length).all (fun i =>
    validB d B (gOf (ss.getD i dSM)) (πf i) &&
    accB d W V (gOf (ss.getD i dSM)) (cinF d W V C0 ss πf i) (Qs i) (πf i).T (πf i).L) &&
  eqMatB d (cinF d W V C0 ss πf ss.length) Cout

/-- The input commitment from tables. -/
def icomT (p : ℕ) (U P : ℕ → ℕ → Mat) (K h : ℕ) : Mat :=
  U h 0 + ∑ c ∈ range (p + 1),
    (if 1 ≤ c ∧ c + h ≤ p then (if K / 2 ^ (p - c - h) % 2 = 1 then U h c else 0)
     else if 1 ≤ c ∧ p < c + h then P h c else 0)

end

section
variable (d w : ℕ) (C : RTC)

/-- **The verifier on tables.** -/
def verT (W V : Mat) (B ℓ t : ℕ) (st : List Bool) (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat) (U P : ℕ → ℕ → Mat) : Bool :=
  fmtOK d w C ℓ st && decide (decT C st = t) && decide (t ≤ 2 ^ C.p) &&
  (List.range (C.p + 1)).all (fun h =>
    if st.getD (offs d w C h) false then
      bit t h && chainBf d W V B (icomT C.p U P (t / 2 ^ h - 1) h) (Dq h) (levsM d C h) (πA d w C st h)
        (bcom d W (ew ((st.drop (offs d w C h + 1)).take (C.width h))))
    else !bit t h)

end

section
variable {d w : ℕ} {C : RTC}

theorem all_congr' {l : List ℕ} {f g : ℕ → Bool} (h : ∀ k ∈ l, f k = g k) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons]
    rw [h a (by simp), ih (fun k hk => h k (by simp [hk]))]

theorem preSz_succ (sm : Step × ℕ) (ss : List (Step × ℕ)) (i : ℕ) :
    preSz d (sm :: ss) (i + 1) = stepSz d (sm.1.1 + sm.2) + preSz d ss i := by
  simp [preSz]

theorem preSz_add_le : ∀ (ss : List (Step × ℕ)) (i : ℕ), i < ss.length →
    preSz d ss i + stepSz d (gOf (ss.getD i dSM)) ≤ nodeSz d ss
  | [], _, h => absurd h (by simp)
  | sm :: ss, 0, _ => by
    simp only [preSz, List.take_zero, List.map_nil, List.sum_nil, zero_add, nodeSz, List.map_cons, List.sum_cons,
      List.getD_cons_zero, gOf]
    omega
  | sm :: ss, i + 1, h => by
    rw [preSz_succ]
    have := preSz_add_le ss i (by simpa using h)
    simp only [nodeSz, List.map_cons, List.sum_cons, List.getD_cons_succ] at this ⊢
    omega

theorem nodeOf_len : ∀ (ss : List (Step × ℕ)) (E : List ℤ), (nodeOf d ss E).length = ss.length
  | [], _ => rfl
  | sm :: ss, E => by simp [nodeOf, nodeOf_len ss]

theorem nodeOf_getD : ∀ (ss : List (Step × ℕ)) (E : List ℤ) (i : ℕ), i < ss.length →
    (nodeOf d ss E).getD i dLP =
      stepOf d (gOf (ss.getD i dSM)) ((E.drop (preSz d ss i)).take (stepSz d (gOf (ss.getD i dSM))))
  | [], _, _, h => absurd h (by simp)
  | sm :: ss, E, 0, _ => by simp [nodeOf, preSz, gOf]
  | sm :: ss, E, i + 1, h => by
    simp only [nodeOf, List.getD_cons_succ]
    rw [nodeOf_getD ss _ i (by simpa using h), preSz_succ, List.drop_drop]

theorem getD_take_drop (E : List ℤ) (pre S q : ℕ) (hq : q < S) :
    ((E.drop pre).take S).getD q 0 = E.getD (pre + q) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos hq]

theorem bitsEnts_getD (n : ℕ) (Bx : List Bool) (q : ℕ) (hq : q < n) :
    (bitsEnts w n Bx).getD q 0 = decI w ((Bx.drop (q * w)).take w) := by
  rw [List.getD_eq_getElem _ _ (by simp [bitsEnts]; exact hq)]; simp [bitsEnts]

theorem slice_slice (l : List Bool) (o S x y k : ℕ) (h : x + y + k ≤ S) :
    ((((l.drop o).take S).drop x).drop y).take k = (l.drop (o + x + y)).take k := by
  apply List.ext_getElem?
  intro n
  simp only [List.getElem?_take, List.getElem?_drop]
  split_ifs with h1 h2 <;> first | rfl | omega | (congr 1; omega)

theorem decSlot_some (h : ℕ) (st : List Bool) :
    (decSlot d w C h ((st.drop (offs d w C h)).take (slotLen d w C h))).isSome = st.getD (offs d w C h) false := by
  unfold decSlot
  have : ((st.drop (offs d w C h)).take (slotLen d w C h)).headD false = st.getD (offs d w C h) false := by
    have hs : 0 < slotLen d w C h := by unfold slotLen; omega
    rcases hl : st.drop (offs d w C h) with _ | ⟨x, l⟩
    · have h0 : st.length - offs d w C h = 0 := by simpa using congrArg List.length hl
      have : st.length ≤ offs d w C h := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]
    · have := congrArg (fun l => l[0]?) hl
      simp only [List.getElem?_drop, add_zero] at this
      rw [List.take_cons hs]; simp [List.getD_eq_getElem?_getD, this]
  split_ifs with hb <;> simp_all

/-- **The decoded slot is read by the accessor.** -/
theorem decSlot_eq (h : ℕ) (st : List Bool) (P : NP)
    (hP : decSlot d w C h ((st.drop (offs d w C h)).take (slotLen d w C h)) = some P) :
    P.y = (st.drop (offs d w C h + 1)).take (C.width h) ∧ P.πs.length = (levsM d C h).length ∧
      ∀ i < (levsM d C h).length, P.πs.getD i dLP = πA d w C st h i := by
  unfold decSlot at hP
  split_ifs at hP
  cases hP
  refine ⟨?_, nodeOf_len _ _, fun i hi => ?_⟩
  · have := slice_slice st (offs d w C h) (slotLen d w C h) 1 0 (C.width h) (by unfold slotLen; omega)
    simpa using this
  · rw [nodeOf_getD _ _ i hi]
    have hpre := preSz_add_le (d := d) _ i hi
    set g := gOf ((levsM d C h).getD i dSM)
    have key : ∀ q < stepSz d g, (((bitsEnts w (nodeSz d (levsM d C h))
        (((st.drop (offs d w C h)).take (slotLen d w C h)).drop (1 + C.width h))).drop (preSz d (levsM d C h) i)).take
        (stepSz d g)).getD q 0 = accE w st (stepOff d w C h i + q * w) := by
      intro q hq
      rw [getD_take_drop _ _ _ _ hq, bitsEnts_getD _ _ _ (by omega)]
      unfold accE stepOff
      rw [slice_slice st _ _ _ _ _ (by
        unfold slotLen
        have : (preSz d (levsM d C h) i + q + 1) * w ≤ nodeSz d (levsM d C h) * w := Nat.mul_le_mul_right _ (by omega)
        rw [add_mul] at this; omega)]
      congr 2; ring
    simp only [stepOf, πA, LPf.mk.injEq]
    constructor
    · funext r μ ν ρ j
      split_ifs with hb
      · obtain ⟨hr, hμ, hν, hρ, hj⟩ := hb
        apply key
        have : (((r * d + μ) * d + ν) * rowsG d g + ρ) * d + j < nT d g := by
          unfold nT; exact enc_lt (enc_lt (enc_lt (enc_lt (by simpa [mul_comm, mul_assoc] using hr) hμ) hν) hρ) hj
        unfold stepSz; omega
      · rfl
    · funext r ρ j
      split_ifs with hb
      · obtain ⟨hr, hρ, hj⟩ := hb
        apply key
        have : (r * rowsG d g + ρ) * d + j < nLc d g := by unfold nLc; exact enc_lt (enc_lt hr hρ) hj
        unfold stepSz; omega
      · rfl

/-- `chainB` on a list equals `chainBf` on its entries. -/
theorem chainB_eq_f (W V : Mat) (B : ℕ) (C0 : Mat) (Qs : ℕ → ℕ → ℕ → ℕ → Mat) (ss : List (Step × ℕ))
    (πs : List LPf) (πf : ℕ → LPf) (Cout : Mat) (hl : πs.length = ss.length)
    (he : ∀ i < ss.length, πs.getD i dLP = πf i) :
    chainB d W V B C0 Qs ss πs Cout = chainBf d W V B C0 Qs ss πf Cout := by
  have hcin : ∀ i ≤ ss.length, cin d W V C0 ss πs i = cinF d W V C0 ss πf i := by
    intro i hi
    unfold cin cinF
    split_ifs with h0
    · rfl
    · rw [he (i - 1) (by omega)]
  unfold chainB chainBf
  rw [hl, show decide (ss.length = ss.length) = true from decide_eq_true rfl, Bool.true_and, hcin _ le_rfl]
  congr 1
  refine all_congr' (fun i hi => ?_)
  rw [List.mem_range] at hi
  rw [he i hi, hcin i hi.le]

theorem accB_congr (W V : Mat) (g : ℕ) {C C' : Mat} {Q Q' : ℕ → ℕ → ℕ → Mat} (T : ℕ → ℕ → ℕ → Mat)
    (L : ℕ → Mat) (hd : 0 < d) (hC : Box2 d C C') (hQ : Box3 d Q Q') :
    accB d W V g C Q T L = accB d W V g C' Q' T L := by
  have hTR : ∀ r < d * d, ∀ μ < d, ∀ ν < d, ∀ i, ∀ j < d,
      accTR d W V g C Q T r μ ν i j = accTR d W V g C' Q' T r μ ν i j := by
    intro r hr μ hμ ν hν i j hj
    unfold accTR
    by_cases hi : i < d
    · simp only [vst, if_pos hi, mm]
      refine sum_congr rfl (fun l hl => ?_)
      rw [hC i hi l (mem_range.1 hl), hQ r hr μ hμ ν hν l (mem_range.1 hl) j hj]
    · simp only [vst, if_neg hi]
  have hLR : ∀ r i j, accLR d W V g C T L r i j = accLR d W V g C' T L r i j := by
    intro r i j
    unfold accLR
    by_cases hi : i < d
    · simp only [vst, if_pos hi, mm]
      refine sum_congr rfl (fun l hl => ?_)
      rw [hC i hi l (mem_range.1 hl)]
    · simp only [vst, if_neg hi]
  unfold accB
  congr 1
  · refine all_congr' (fun k hk => ?_)
    rw [List.mem_range] at hk
    set G := (g + 2) * d
    have hG : 0 < G := by positivity
    have hr : k / d / G / d / d < d * d := by
      repeat rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc k < d * d * d * d * G * d := hk
        _ = d * d * d * d * G * d := rfl
        _ = _ := by ring
    rw [hTR _ hr _ (Nat.mod_lt _ hd) _ (Nat.mod_lt _ hd) _ _ (Nat.mod_lt _ hd)]
  · exact all_congr' (fun k _ => by rw [hLR])

theorem eqMatB_congr {A A' : Mat} (Bm : Mat) (hd : 0 < d) (h : Box2 d A A') : eqMatB d A Bm = eqMatB d A' Bm := by
  unfold eqMatB
  refine all_congr' (fun k hk => ?_)
  rw [List.mem_range] at hk
  rw [h _ (by rw [Nat.div_lt_iff_lt_mul hd]; exact hk) _ (Nat.mod_lt _ hd)]

/-- `chainBf` reads `C0` and the digests only on the box. -/
theorem chainBf_congr (hd : 0 < d) (W V : Mat) (B : ℕ) {C0 C0' : Mat} {Qs Qs' : ℕ → ℕ → ℕ → ℕ → Mat}
    (ss : List (Step × ℕ)) (πf : ℕ → LPf) (Cout : Mat) (hC : Box2 d C0 C0')
    (hQ : ∀ i < ss.length, Box3 d (Qs i) (Qs' i)) :
    chainBf d W V B C0 Qs ss πf Cout = chainBf d W V B C0' Qs' ss πf Cout := by
  have hcin : ∀ i, Box2 d (cinF d W V C0 ss πf i) (cinF d W V C0' ss πf i) := by
    intro i; unfold cinF; split_ifs
    · exact hC
    · exact box2_refl _
  unfold chainBf
  congr 1
  · refine all_congr' (fun i hi => ?_)
    rw [List.mem_range] at hi
    rw [accB_congr W V _ _ _ hd (hcin i) (hQ i hi)]
  · exact eqMatB_congr Cout hd (hcin _)

theorem icomT_congr (p : ℕ) {U U' P P' : ℕ → ℕ → Mat} (K h : ℕ)
    (hU : ∀ c ≤ p, Box2 d (U h c) (U' h c)) (hP : ∀ c ≤ p, Box2 d (P h c) (P' h c)) :
    Box2 d (icomT p U P K h) (icomT p U' P' K h) := by
  intro i hi j hj
  simp only [icomT, Pi.add_apply, Finset.sum_apply]
  rw [hU 0 (Nat.zero_le _) i hi j hj]
  congr 1
  refine sum_congr rfl (fun c hc => ?_)
  rw [mem_range] at hc
  split_ifs
  · exact hU c (by omega) i hi j hj
  · rfl
  · exact hP c (by omega) i hi j hj
  · rfl

theorem icom_eq_T (W : Mat) (p K h : ℕ) : icom d W p K h = icomT p (cU d W) (cP d W p) K h := rfl

/-- **The table verifier is the verifier** when the tables are honest on the box. -/
theorem verT_eq (hd : 0 < d) (W V : Mat) (B ℓ t : ℕ) (st : List Bool) (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat)
    (U P : ℕ → ℕ → Mat)
    (hD : ∀ h ≤ C.p, ∀ i < (levsM d C h).length, Box3 d (Dq h i) (digests d C W V h i))
    (hU : ∀ h ≤ C.p, ∀ c ≤ C.p, Box2 d (U h c) (cU d W h c) ∧ Box2 d (P h c) (cP d W C.p h c)) :
    verT d w C W V B ℓ t st Dq U P = verBits d w C W V B ℓ t st := by
  unfold verT verBits
  congr 1
  refine all_congr' (fun h hh => ?_)
  rw [List.mem_range] at hh
  rw [decSlots_getD st h (by omega)]
  have hs := decSlot_some (d := d) (w := w) (C := C) h st
  rcases hdec : decSlot d w C h ((st.drop (offs d w C h)).take (slotLen d w C h)) with _ | Q
  · rw [hdec] at hs
    simp only [Option.isSome_none] at hs
    rw [← hs]; rfl
  · rw [hdec] at hs
    simp only [Option.isSome_some] at hs
    rw [← hs, if_pos rfl]
    obtain ⟨hy, hl, he⟩ := decSlot_eq h st Q hdec
    simp only
    rw [hy, chainB_eq_f W V B _ _ _ _ (πA d w C st h) _ hl he]
    congr 1
    refine chainBf_congr hd W V B _ _ _ ?_ (hD h (by omega))
    rw [icom_eq_T]
    exact icomT_congr _ _ _ (fun c hc => (hU h (by omega) c hc).1) (fun c hc => (hU h (by omega) c hc).2)

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_locate -/
section

/-! Trace a difference between accepting states to one table column or an output commitment collision. -/
namespace PPADSIS.SubexpSIS.U6
open Finset PPADSIS.SubexpSIS

def tableAt (π : LPf) (useT : Bool) (r μ ν : ℕ) : Mat :=
  if useT then π.T r μ ν else π.L r

def LayerCollision (d : ℕ) (W V : Mat) (B g : ℕ) (π π' : LPf) : Prop :=
  ∃ useT r μ ν k j, r < d*d ∧ μ < d ∧ ν < d ∧ k ≤ g ∧ j < d ∧
    let v := fun c => (tableAt π useT r μ ν - tableAt π' useT r μ ν) (k*lB d+c) j
    TopCollision d W V v ∧ ∀ c, |v c| ≤ (2*B : ℕ)

theorem locate_layer {d B g : ℕ} {W V C : Mat} (hd : 0 < d) (hW : Sup d (mC d) W)
    {Q : ℕ → ℕ → ℕ → Mat} {π π' : LPf} (h1 : ValidP d B g π) (h2 : ValidP d B g π')
    (ha : Acc d W V g C Q π.T π.L) (hb : Acc d W V g C Q π'.T π'.L) (hne : ¬ EqP d π π') :
    LayerCollision d W V B g π π' := by
  have chooseCol (t : Bool) (r μ ν : ℕ) (hr : r < d*d) (hμ : μ < d) (hν : ν < d)
      (hne' : tableAt π t r μ ν ≠ tableAt π' t r μ ν)
      (hz : ∀ i < (g+1)*d, ∀ j < d, mm ((g+1)*lB d) (bg d W V g) (tableAt π t r μ ν - tableAt π' t r μ ν) i j = 0) :
      LayerCollision d W V B g π π' := by
    have hs : Sup ((g+1)*lB d) d (tableAt π t r μ ν - tableAt π' t r μ ν) := by
      intro i j hij
      cases t <;> simp [tableAt, h1.1 r μ ν i j hij, h2.1 r μ ν i j hij, h1.2.1 r i j hij, h2.2.1 r i j hij]
    obtain ⟨k,hk,j,hj,ht⟩ := locate_block hd hW hs (sub_ne_zero.mpr hne') hz
    refine ⟨t,r,μ,ν,k,j,hr,hμ,hν,hk,hj,ht,fun c => ?_⟩
    change |tableAt π t r μ ν _ j - tableAt π' t r μ ν _ j| ≤ _
    apply (abs_sub _ _).trans
    cases t <;> simp only [tableAt, Bool.false_eq_true, if_false, if_true, Nat.cast_mul, Nat.cast_ofNat] <;>
      first | linarith [h1.2.2.2 r (k*lB d+c) j,h2.2.2.2 r (k*lB d+c) j]
            | linarith [h1.2.2.1 r μ ν (k*lB d+c) j,h2.2.2.1 r μ ν (k*lB d+c) j]
  by_cases ht : ∀ r < d*d, ∀ μ < d, ∀ ν < d, π.T r μ ν = π'.T r μ ν
  · have hL : ¬ ∀ r < d*d, π.L r = π'.L r := fun hh => hne ⟨ht,hh⟩
    push_neg at hL
    obtain ⟨r,hr,hn⟩ := hL
    refine chooseCol false r 0 0 hr hd hd hn (fun i hi j hj => ?_)
    have hR : derR d W V g π.T r = derR d W V g π'.T r := by
      funext i j
      simp only [derR]
      congr 3
      exact sum_congr rfl (fun μ hμ => ht r hr μ (mem_range.mp hμ) μ (mem_range.mp hμ))
    simp only [tableAt, Bool.false_eq_true, if_false, mm_sub_right, Pi.sub_apply]
    rw [(ha r hr).2 i (by nlinarith) j hj, (hb r hr).2 i (by nlinarith) j hj, hR,
      vst_top_eq g _ _ _ i j hi, sub_self]
  · push_neg at ht
    obtain ⟨r,hr,μ,hμ,ν,hν,hn⟩ := ht
    refine chooseCol true r μ ν hr hμ hν hn (fun i hi j hj => ?_)
    simp only [tableAt, if_true, mm_sub_right, Pi.sub_apply]
    rw [(ha r hr).1 μ hμ ν hν i (by nlinarith) j hj, (hb r hr).1 μ hμ ν hν i (by nlinarith) j hj,
      vst_top_eq g _ _ _ i j hi, sub_self]

theorem locate_chain {d B : ℕ} {W V : Mat} (hd : 0 < d) (hW : Sup d (mC d) W) :
    ∀ (ss : List (Step × ℕ)) (ps ps' : List LPf) (cin co co' : Mat),
      chainOK d W V B cin ss ps co → chainOK d W V B cin ss ps' co' → ¬ List.Forall₂ (EqP d) ps ps' →
      ∃ i < ss.length, LayerCollision d W V B (gOf (ss.getD i dSM)) (ps.getD i dLP) (ps'.getD i dLP)
  | [], [], [], _, _, _, _, _, hn => False.elim (hn .nil)
  | [], _ :: _, _, _, _, _, h, _, _ => False.elim h
  | [], [], _ :: _, _, _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, _, _, h, _, _ => False.elim h
  | _ :: _, _ :: _, [], _, _, _, _, h, _ => False.elim h
  | (s,m)::ss, π::ps, π'::ps', cin, co, co', h1, h2, hn => by
    obtain ⟨v1,a1,c1⟩ := h1
    obtain ⟨v2,a2,c2⟩ := h2
    by_cases he : EqP d π π'
    · rw [derY_eqP W V _ π π' he] at c1
      obtain ⟨i,hi,h⟩ := locate_chain hd hW ss ps ps' _ co co' c1 c2 (fun hh => hn (.cons he hh))
      exact ⟨i+1,by simpa,by simpa [List.getD_eq_getElem?_getD] using h⟩
    · exact ⟨0,by simp,by simpa [List.getD_eq_getElem?_getD,gOf] using locate_layer hd hW v1 v2 a1 a2 he⟩

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_pp -/
section

/-! # Corollary 6.16, part 44: the preprocessed tables -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.U6P

section
variable {d : ℕ}

/-- The shape of the steps of an admissible circuit. -/
theorem levsM_shape (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (h : ℕ) (hh : h ≤ C.p) (s : Step) (m : ℕ)
    (hsm : (s, m) ∈ levsM d C h) :
    s.1 ≤ 1 ∧ s.1 + m ≤ h ∧ (∀ t ∈ s.2, |t.2.2.2| ≤ 1) ∧ s.2.length ≤ L0 d + 4 ∧ StepOK d s := by
  obtain ⟨k, hk, rfl, hs⟩ := mem_levsM C h s _ hsm
  simp only [lev] at hs
  split_ifs at hs with hk0
  · simp only [List.mem_map] at hs
    obtain ⟨l, hl, rfl⟩ := hs
    have hleaf : C.leaf.nIn + C.leaf.gates.length + 2 ≤ L0 d := by
      have : C.leaf.size ≤ C.size := by simp [RTC.size]
      simp only [Circuit.size] at this; omega
    exact ⟨by simp, by simp, coef_circ _ l hl, by have := len_circ _ hC.2.1 l hl; simp; omega,
      circLayers_ok _ hC.2.1 hleaf l hl⟩
  · have hcs := combAt_size C hC k (by omega) (by omega)
    have hwf := hC.2.2.2 k (by omega) (by omega)
    simp only [List.mem_cons, List.mem_map] at hs
    rcases hs with h1 | ⟨l, hl, h1⟩
    · cases h1
      have hv : 2 * C.width (k - 1) + 2 ≤ L0 d := by
        have := hwf.2; simp only [Circuit.size] at hcs; omega
      refine ⟨le_rfl, by omega, coef_first _ _, ?_, firstLayer_ok _ hv⟩
      simp [firstLayer]; omega
    · cases h1
      exact ⟨by simp, by simp, coef_circ _ l hl, by have := len_circ _ hwf.1 l hl; simp only [Circuit.size] at hcs; simp; omega,
        circLayers_ok _ hwf.1 (by simp only [Circuit.size] at hcs; omega) l hl⟩

/-- **The honest digests are bounded** on the box. -/
theorem digest_bound (hd : 0 < d) (W V : Mat) (hW : Bin W) (hV : Bin V) (C : RTC) (hC : C.WF)
    (hL : C.size + 2 ≤ L0 d) (h : ℕ) (hh : h ≤ C.p) (s : Step) (m : ℕ) (hsm : (s, m) ∈ levsM d C h) :
    ∀ k ≤ m, ∀ r < d * d, ∀ μ < d, ∀ ν < d, ∀ i < d, ∀ j < d,
      (hQ d W V s.1 (tauOf s.2) s.2.length k r μ ν i j).natAbs ≤ (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) := by
  intro k hk r _ μ _ ν _ i hi j hj
  obtain ⟨ha, hag, hcoef, hlen, hok⟩ := levsM_shape C hC hL h hh s m hsm
  have hτ : ∀ k' < s.2.length, (tauOf s.2 k').1 < len d s.1 ∧ (tauOf s.2 k').2.1 < len d s.1 ∧ |(tauOf s.2 k').2.2.2| ≤ 1 :=
    fun k' hk' => ⟨(hok _ (mem_tauOf _ k' hk')).1, (hok _ (mem_tauOf _ k' hk')).2.1, hcoef _ (mem_tauOf _ k' hk')⟩
  obtain ⟨hQb, -, -, -⟩ := hP_bound hd W V hW hV s.1 ha (tauOf s.2) s.2.length hτ k 0 (fun l _ => by simp)
  have := hQb r μ ν i hi j hj
  rw [hP_Q] at this
  have hS1 : 1 ≤ Sz d s.2.length := (Sz_facts hd _).2.2.2.2.2
  have hmono : (Sz d s.2.length ^ 9) ^ (k + 1) ≤ (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) := by
    calc (Sz d s.2.length ^ 9) ^ (k + 1) ≤ (Sz d (L0 d + 4) ^ 9) ^ (k + 1) := by gcongr; exact Sz_mono _ _ hlen
      _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by have := (Sz_facts hd (L0 d + 4)).2.2.2.2.2; omega))
          (by omega)
  zify
  calc |hQ d W V s.1 (tauOf s.2) s.2.length k r μ ν i j| ≤ (((Sz d s.2.length ^ 9) ^ (k + 1) : ℕ) : ℤ) := this
    _ ≤ _ := by exact_mod_cast hmono

end

/-! ### The table list stored in `pp` -/

section
variable (d : ℕ) (W V : Mat) (B : ℕ) (C : RTC)

/-- Step slots per height. -/
def SS : ℕ := (C.p + 1) * (C.size + 2)

def qStep (h i : ℕ) : List ℤ :=
  if i < (levsM d C h).length then
    qFold d W V B ((levsM d C h).getD i dSM).1.1 (tauOf ((levsM d C h).getD i dSM).1.2)
      ((levsM d C h).getD i dSM).1.2.length ((levsM d C h).getD i dSM).2
  else List.replicate (E5 d) 0

def qTab : List ℤ := ((List.range ((C.p + 1) * SS C)).map (fun q => qStep d W V B C (q / SS C) (q % SS C))).flatten
def cTab : List ℤ := ((List.range (C.p + 1)).map (fun h => cuFold d C.p W B h)).flatten
def ppTab : List ℤ := qTab d W V B C ++ cTab d W B C

/-- The digest reader. -/
def DqR (T : List ℤ) (h i : ℕ) : ℕ → ℕ → ℕ → Mat := fun r μ ν ρ j =>
  if r < d * d ∧ μ < d ∧ ν < d ∧ ρ < d ∧ j < d then T.getD ((h * SS C + i) * E5 d + idx5 d r μ ν ρ j) 0 else 0

/-- The commitment-table reader (`s = 0`: `cU`, `s = 1`: `cP`). -/
def CuR (s : ℕ) (T : List ℤ) (h c : ℕ) : Mat := fun i j =>
  if c < C.p + 1 ∧ i < d ∧ j < d then
    T.getD ((C.p + 1) * SS C * E5 d + h * EU d C.p + cuIdx d C.p s c i j) 0 else 0

end

section
variable {d : ℕ}

theorem flatten_getD (E n : ℕ) (f : ℕ → List ℤ) (hf : ∀ q < n, (f q).length = E) (q k : ℕ) (hq : q < n) (hk : k < E) :
    ((List.range n).map f).flatten.getD (q * E + k) 0 = (f q).getD k 0 := by
  have hb := flat_block E ((List.range n).map f) (by
    intro b hb; simp only [List.mem_map, List.mem_range] at hb; obtain ⟨q', hq', rfl⟩ := hb; exact hf q' hq')
    q (by simpa using hq)
  rw [← getD_take_drop _ _ _ _ hk, hb]
  simp [List.getElem!_eq_getElem?_getD, hq]

theorem flatten_len (E n : ℕ) (f : ℕ → List ℤ) (hf : ∀ q < n, (f q).length = E) :
    ((List.range n).map f).flatten.length = n * E := by
  rw [List.length_flatten, List.map_map]
  have : ((List.range n).map (List.length ∘ f)) = (List.range n).map (fun _ => E) :=
    List.map_congr_left (fun q hq => by simp only [Function.comp_apply]; exact hf q (List.mem_range.1 hq))
  rw [this]; simp

theorem clampL_length (E Bd : ℕ) (T : List ℤ) : (clampL E Bd T).length = E := by
  unfold clampL; split_ifs with h
  · exact h.1
  · simp

theorem foldl_clamp_len {β : Type} (E Bd : ℕ) (f : List ℤ → β → List ℤ) :
    ∀ (l : List β) (acc : List ℤ), acc.length = E → (l.foldl (fun T x => clampL E Bd (f T x)) acc).length = E
  | [], _, h => h
  | x :: l, acc, _ => foldl_clamp_len E Bd f l _ (clampL_length _ _ _)

theorem qFold_len (W V : Mat) (B a : ℕ) (τ : ℕ → Term) (K m : ℕ) : (qFold d W V B a τ K m).length = E5 d :=
  foldl_clamp_len _ _ _ _ _ (clampL_length _ _ _)

theorem cuFold_len (p : ℕ) (W : Mat) (B h : ℕ) : (cuFold d p W B h).length = EU d p :=
  foldl_clamp_len _ _ _ _ _ (clampL_length _ _ _)

theorem qStep_len (W V : Mat) (B : ℕ) (C : RTC) (h i : ℕ) : (qStep d W V B C h i).length = E5 d := by
  unfold qStep; split_ifs
  · exact qFold_len _ _ _ _ _ _ _
  · simp

theorem qTab_len (W V : Mat) (B : ℕ) (C : RTC) : (qTab d W V B C).length = (C.p + 1) * SS C * E5 d :=
  flatten_len _ _ _ (fun q _ => qStep_len W V B C _ _)

/-- **The digest reader is honest** on the box. -/
theorem DqR_honest (hd : 0 < d) (W V : Mat) (hW : Bin W) (hV : Bin V) (B : ℕ) (C : RTC) (hC : C.WF)
    (hL : C.size + 2 ≤ L0 d) (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B) (h : ℕ) (hh : h ≤ C.p)
    (i : ℕ) (hi : i < (levsM d C h).length) :
    Box3 d (DqR d C (ppTab d W V B C) h i) (digests d C W V h i) := by
  have hS : i < SS C := lt_of_lt_of_le hi ((levsM_len C hC h hh).trans (Nat.mul_le_mul_right _ (by omega)))
  have hq : h * SS C + i < (C.p + 1) * SS C := by nlinarith
  set sm := (levsM d C h).getD i dSM
  have hmem : (sm.1, sm.2) ∈ levsM d C h := by
    simp only [sm, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hfold := qFold_eq hd W V B sm.1.1 (tauOf sm.1.2) sm.1.2.length sm.2
    (fun k hk r hr μ hμ ν hν i' hi' j hj => (digest_bound hd W V hW hV C hC hL h hh _ _ hmem k hk r hr μ hμ ν hν i' hi' j hj).trans hB)
  intro r hr μ hμ ν hν ρ hρ j hj
  have hk := idx5_lt hr hμ hν hρ hj
  simp only [DqR, if_pos (show r < d * d ∧ μ < d ∧ ν < d ∧ ρ < d ∧ j < d from ⟨hr, hμ, hν, hρ, hj⟩), ppTab]
  rw [List.getD_append _ _ _ _ (by rw [qTab_len]; nlinarith), qTab,
    flatten_getD _ _ _ (fun q _ => qStep_len W V B C _ _) _ _ hq hk]
  rw [show (h * SS C + i) / SS C = h by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hS, zero_add],
    show (h * SS C + i) % SS C = i by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hS]]
  simp only [qStep, if_pos hi]
  show (qFold d W V B sm.1.1 (tauOf sm.1.2) sm.1.2.length sm.2).getD _ 0 = _
  rw [hfold]
  have := unflat_flat hd (hQ d W V sm.1.1 (tauOf sm.1.2) sm.1.2.length sm.2) r hr μ hμ ν hν ρ hρ j hj
  simp only [unflat3, if_pos (show r < d * d ∧ μ < d ∧ ν < d ∧ ρ < d ∧ j < d from ⟨hr, hμ, hν, hρ, hj⟩)] at this
  exact this

/-- **The commitment-table readers are honest** on the box. -/
theorem CuR_honest (hd : 0 < d) (W V : Mat) (hW : Bin W) (B : ℕ) (C : RTC)
    (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B) (h : ℕ) (hh : h ≤ C.p) (c : ℕ) (hc : c ≤ C.p) :
    Box2 d (CuR d C 0 (ppTab d W V B C) h c) (cU d W h c) ∧
      Box2 d (CuR d C 1 (ppTab d W V B C) h c) (cP d W C.p h c) := by
  have hLB : L0 d ^ (h + 1) ≤ B := by
    refine le_trans ?_ hB
    have h1 : L0 d ≤ Sz d (L0 d + 4) ^ 9 :=
      (Sz_facts hd _).2.2.2.1.trans (Nat.le_self_pow (by norm_num) _)
    calc L0 d ^ (h + 1) ≤ (Sz d (L0 d + 4) ^ 9) ^ (h + 1) := Nat.pow_le_pow_left h1 _
      _ ≤ _ := Nat.pow_le_pow_right (by have := L0_pos hd; omega) (by omega)
  have hfold := cuFold_eq (p := C.p) hd W hW B h hLB
  have hr := cuRd_flat (p := C.p) hd (cU d W h) (cP d W C.p h) c (by omega)
  have key : ∀ s < 2, ∀ i < d, ∀ j < d, CuR d C s (ppTab d W V B C) h c i j = cuRd d C.p s (cuFold d C.p W B h) c i j := by
    intro s hs i hi j hj
    simp only [CuR, cuRd, if_pos (show c < C.p + 1 ∧ i < d ∧ j < d from ⟨by omega, hi, hj⟩), ppTab]
    rw [List.getD_append_right _ _ _ _ (by rw [qTab_len]; omega), qTab_len, cTab,
      show (C.p + 1) * SS C * E5 d + h * EU d C.p + cuIdx d C.p s c i j - (C.p + 1) * SS C * E5 d =
        h * EU d C.p + cuIdx d C.p s c i j by omega,
      flatten_getD _ _ _ (fun q _ => cuFold_len _ _ _ _) _ _ (by omega) (cuIdx_lt hs (by omega) hi hj)]
  rw [hfold] at key
  exact ⟨fun i hi j hj => (key 0 (by norm_num) i hi j hj).trans (hr.1 i hi j hj),
    fun i hi j hj => (key 1 (by norm_num) i hi j hj).trans (hr.2 i hi j hj)⟩

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_gen -/
section

/-! # Corollary 6.16, part 46: the verifier over circuit data, and the bit readers -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.U6P PPADSIS.SubexpSIS.Parse

/-- The circuit data the algorithms use. -/
structure CD where
  p : ℕ
  wid : ℕ → ℕ
  lv : ℕ → List (Step × ℕ)
  sz : ℕ

def cdOf (d : ℕ) (C : RTC) : CD := ⟨C.p, C.width, levsM d C, C.size⟩

def sizeR (rr : RR) : ℕ := (rr.2.1.1 + rr.2.1.2.1.length) + (rr.2.2.map (fun cr => cr.1 + cr.2.1.length)).sum

def cdR (d : ℕ) (rr : RR) : CD := ⟨rr.1, widthR rr, levsMR (L0 d) rr, sizeR rr⟩

section
variable (d w : ℕ) (D : CD)

def slotLenG (h : ℕ) : ℕ := 1 + D.wid h + nodeSz d (D.lv h) * w
def offsG (h : ℕ) : ℕ := D.p + 1 + ((List.range h).map (slotLenG d w D)).sum
def decTG (st : List Bool) : ℕ := valBE (st.take (D.p + 1))
def fmtOKG (ℓ : ℕ) (st : List Bool) : Bool :=
  decide (st.length = ℓ) && decide (offsG d w D (D.p + 1) ≤ ℓ) &&
  (List.range (D.p + 1)).all (fun h => slotFmt ((st.drop (offsG d w D h)).take (slotLenG d w D h))) &&
  (st.drop (offsG d w D (D.p + 1))).all (fun b => !b)
def stepOffG (h i : ℕ) : ℕ := offsG d w D h + 1 + D.wid h + preSz d (D.lv h) i * w

def πAG (st : List Bool) (h i : ℕ) : LPf :=
  ⟨fun r μ ν ρ j => if r < d * d ∧ μ < d ∧ ν < d ∧ ρ < rowsG d (gOf ((D.lv h).getD i dSM)) ∧ j < d then
      accE w st (stepOffG d w D h i + ((((r * d + μ) * d + ν) * rowsG d (gOf ((D.lv h).getD i dSM)) + ρ) * d + j) * w)
    else 0,
   fun r ρ j => if r < d * d ∧ ρ < rowsG d (gOf ((D.lv h).getD i dSM)) ∧ j < d then
      accE w st (stepOffG d w D h i + (nT d (gOf ((D.lv h).getD i dSM)) +
        (r * rowsG d (gOf ((D.lv h).getD i dSM)) + ρ) * d + j) * w)
    else 0⟩

def verTG (W V : Mat) (B ℓ t : ℕ) (st : List Bool) (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat) (U P : ℕ → ℕ → Mat) : Bool :=
  fmtOKG d w D ℓ st && decide (decTG D st = t) && decide (t ≤ 2 ^ D.p) &&
  (List.range (D.p + 1)).all (fun h =>
    if st.getD (offsG d w D h) false then
      bit t h && chainBf d W V B (icomT D.p U P (t / 2 ^ h - 1) h) (Dq h) (D.lv h) (πAG d w D st h)
        (bcom d W (ew ((st.drop (offsG d w D h + 1)).take (D.wid h))))
    else !bit t h)

def SSG : ℕ := (D.p + 1) * (D.sz + 2)

/-- The digest reader on the bits of `pp`. -/
def DqB (ppb : List Bool) (h i : ℕ) : ℕ → ℕ → ℕ → Mat := fun r μ ν ρ j =>
  if r < d * d ∧ μ < d ∧ ν < d ∧ ρ < d ∧ j < d then
    accE w ppb (((h * SSG D + i) * E5 d + idx5 d r μ ν ρ j) * w) else 0

/-- The commitment-table reader on the bits of `pp`. -/
def CuB (s : ℕ) (ppb : List Bool) (h c : ℕ) : Mat := fun i j =>
  if c < D.p + 1 ∧ i < d ∧ j < d then
    accE w ppb (((D.p + 1) * SSG D * E5 d + h * EU d D.p + cuIdx d D.p s c i j) * w) else 0

end

section
variable {d w : ℕ}

theorem verT_G (C : RTC) (W V : Mat) (B ℓ t : ℕ) (st : List Bool) (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat) (U P : ℕ → ℕ → Mat) :
    verT d w C W V B ℓ t st Dq U P = verTG d w (cdOf d C) W V B ℓ t st Dq U P := rfl

theorem levR_eq_all (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (k : ℕ) :
    levR (L0 d) (rRep C) k = lev d C k := by
  by_cases hk : k ≤ C.p
  · exact levR_eq d C hC hL k hk
  · have he : C.combAt k = Circuit.empty := by
      simp only [RTC.combAt]; rw [List.getD_eq_default _ _ (by rw [hC.1]; omega)]
    unfold levR lev
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [rRep]
    rw [combAt_rep, he, circLayersR_eq _ _ (by simp [Circuit.WF, Circuit.empty]) (by simp [Circuit.empty]; omega),
      show widthR (C.p, cRep C.leaf, C.comb.map cRep) (k - 1) = C.width (k - 1) from widthR_eq C (k - 1)]

theorem cdR_rRep (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) : cdR d (rRep C) = cdOf d C := by
  unfold cdR cdOf
  congr 1
  · funext h; exact widthR_eq C h
  · funext h
    unfold levsMR levsM
    exact List.flatMap_congr (fun k _ => by rw [levR_eq_all C hC hL k])
  · unfold sizeR RTC.size rRep Circuit.size cRep
    simp [List.map_map, Function.comp_def]

/-- An entry read from `entsBits`. -/
theorem accE_ents (hw : 1 ≤ w) (E : List ℤ) (hE : ∀ v ∈ E, |v| < 2 ^ (w - 1)) (q : ℕ) (hq : q < E.length) :
    accE w (entsBits w E) (q * w) = E.getD q 0 := by
  unfold accE entsBits
  rw [List.flatMap_def, flat_block w (E.map (encI w)) (by simp [encI_len]) q (by simpa using hq)]
  simp [hq, List.getD_eq_getElem?_getD]
  rw [decI_encI w hw _ (hE _ (List.getElem_mem hq))]

theorem clampL_bound (E Bd : ℕ) (T : List ℤ) : ∀ x ∈ clampL E Bd T, x.natAbs ≤ Bd := by
  intro x hx; unfold clampL at hx; split_ifs at hx with h
  · have := (List.all_eq_true.1 h.2) x hx; simpa using this
  · rw [List.mem_replicate] at hx; rw [hx.2]; simp

theorem foldl_clamp_bound {β : Type} (E Bd : ℕ) (f : List ℤ → β → List ℤ) :
    ∀ (l : List β) (acc : List ℤ), (∀ x ∈ acc, x.natAbs ≤ Bd) →
      ∀ x ∈ l.foldl (fun T y => clampL E Bd (f T y)) acc, x.natAbs ≤ Bd
  | [], _, h => h
  | y :: l, acc, _ => foldl_clamp_bound E Bd f l _ (clampL_bound _ _ _)

theorem ppTab_bound (W V : Mat) (B : ℕ) (C : RTC) : ∀ x ∈ ppTab d W V B C, x.natAbs ≤ B := by
  intro x hx
  simp only [ppTab, List.mem_append, qTab, cTab, List.mem_flatten, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨l, ⟨q, _, rfl⟩, hl⟩ | ⟨l, ⟨h, _, rfl⟩, hl⟩
  · unfold qStep at hl; split_ifs at hl
    · exact foldl_clamp_bound _ _ _ _ _ (clampL_bound _ _ _) x hl
    · rw [List.mem_replicate] at hl; rw [hl.2]; simp
  · exact foldl_clamp_bound _ _ _ _ _ (clampL_bound _ _ _) x hl

theorem ppTab_len (W V : Mat) (B : ℕ) (C : RTC) :
    (ppTab d W V B C).length = (C.p + 1) * SS C * E5 d + (C.p + 1) * EU d C.p := by
  rw [ppTab, List.length_append, qTab_len, cTab, flatten_len _ _ _ (fun q _ => cuFold_len _ _ _ _)]

/-- **The bit readers are honest** (digests). -/
theorem DqB_honest (hd : 0 < d) (hw : 1 ≤ w) (W V : Mat) (hW : Bin W) (hV : Bin V) (B : ℕ) (hBw : B < 2 ^ (w - 1))
    (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B) (h : ℕ)
    (hh : h ≤ C.p) (i : ℕ) (hi : i < (levsM d C h).length) :
    Box3 d (DqB d w (cdOf d C) (entsBits w (ppTab d W V B C)) h i) (digests d C W V h i) := by
  refine box3_trans (fun r hr μ hμ ν hν ρ hρ j hj => ?_) (DqR_honest hd W V hW hV B C hC hL hB h hh i hi)
  have hS : i < SS C := lt_of_lt_of_le hi ((levsM_len C hC h hh).trans (Nat.mul_le_mul_right _ (by omega)))
  have hk := idx5_lt hr hμ hν hρ hj
  have hq : (h * SS C + i) * E5 d + idx5 d r μ ν ρ j < (ppTab d W V B C).length := by
    rw [ppTab_len]
    have : h * SS C + i + 1 ≤ (C.p + 1) * SS C := by nlinarith
    nlinarith
  simp only [DqB, DqR, if_pos (show r < d * d ∧ μ < d ∧ ν < d ∧ ρ < d ∧ j < d from ⟨hr, hμ, hν, hρ, hj⟩)]
  exact accE_ents hw _ (fun v hv => by
    have := ppTab_bound (d := d) W V B C v hv; zify at this
    exact lt_of_le_of_lt this (by exact_mod_cast hBw)) _ hq

/-- **The bit readers are honest** (commitment tables). -/
theorem CuB_honest (hd : 0 < d) (hw : 1 ≤ w) (W V : Mat) (hW : Bin W) (B : ℕ) (hBw : B < 2 ^ (w - 1))
    (C : RTC) (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B) (h : ℕ) (hh : h ≤ C.p) (c : ℕ) (hc : c ≤ C.p) :
    Box2 d (CuB d w (cdOf d C) 0 (entsBits w (ppTab d W V B C)) h c) (cU d W h c) ∧
      Box2 d (CuB d w (cdOf d C) 1 (entsBits w (ppTab d W V B C)) h c) (cP d W C.p h c) := by
  obtain ⟨h0, h1⟩ := CuR_honest hd W V hW B C hB h hh c hc
  have key : ∀ s < 2, ∀ i < d, ∀ j < d, CuB d w (cdOf d C) s (entsBits w (ppTab d W V B C)) h c i j =
      CuR d C s (ppTab d W V B C) h c i j := by
    intro s hs i hi j hj
    simp only [CuR, if_pos (show c < C.p + 1 ∧ i < d ∧ j < d from ⟨by omega, hi, hj⟩)]
    unfold CuB
    rw [if_pos (show c < (cdOf d C).p + 1 ∧ i < d ∧ j < d from ⟨by simp only [cdOf]; omega, hi, hj⟩)]
    refine accE_ents hw _ (fun v hv => by
      have := ppTab_bound (d := d) W V B C v hv; zify at this
      exact lt_of_le_of_lt this (by exact_mod_cast hBw)) _ ?_
    rw [ppTab_len]
    have := cuIdx_lt (d := d) (p := C.p) hs (show c < C.p + 1 by omega) hi hj
    have : h * EU d C.p + EU d C.p ≤ (C.p + 1) * EU d C.p := by nlinarith
    show (C.p + 1) * SS C * E5 d + h * EU d C.p + cuIdx d C.p s c i j < (C.p + 1) * SS C * E5 d + (C.p + 1) * EU d C.p
    omega
  exact ⟨fun i hi j hj => (key 0 (by norm_num) i hi j hj).trans (h0 i hi j hj),
    fun i hi j hj => (key 1 (by norm_num) i hi j hj).trans (h1 i hi j hj)⟩

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_scheme -/
section

/-! # Corollary 6.16, part 45: the scheme -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

section
variable (a b : ℕ)

open Polynomial in
/-- The coin polynomial of `Setup`. -/
noncomputable def cS : ℕ[X] := C (64 * (2 ^ (16 * (a + b + 1)) * 4) ^ (4 * (a + b))) * (X + 2) ^ (8 * (a + b))

/-- **The uuSNARG** of Corollary 6.16 (for `e = a / b`), with height bound `max λ 1`. -/
noncomputable def scheme : UUSNARG where
  H := fun lam => max lam 1
  setup := ⟨cS a b, fun lN cs => encStr (unary lN.1) ++ encStr (unary lN.2) ++ cs.take (KS a b lN.1 lN.2)⟩
  preprocess := fun crs C => encStr C.enc ++ entsBits (wS a b (crsLN crs).1 (crsLN crs).2)
    (ppTab (dS a b (crsLN crs).1 (crsLN crs).2) (crsW a b crs) (crsV a b crs) (BS a b (crsLN crs).1 (crsLN crs).2) C)
  init := fun crs _ => List.replicate (ℓS a b (crsLN crs).1 (crsLN crs).2) false
  update := fun crs pp st => updBits (dS a b (crsLN crs).1 (crsLN crs).2) (wS a b (crsLN crs).1 (crsLN crs).2)
    (rtcOf (parseR (pBits pp))) (crsW a b crs) (crsV a b crs) (BS a b (crsLN crs).1 (crsLN crs).2) (ℓS a b (crsLN crs).1 (crsLN crs).2) st
  verify := fun crs pp t st => verBits (dS a b (crsLN crs).1 (crsLN crs).2) (wS a b (crsLN crs).1 (crsLN crs).2)
    (rtcOf (parseR (pBits pp))) (crsW a b crs) (crsV a b crs) (BS a b (crsLN crs).1 (crsLN crs).2) (ℓS a b (crsLN crs).1 (crsLN crs).2) t st
  output := fun crs pp st => outBits (dS a b (crsLN crs).1 (crsLN crs).2) (wS a b (crsLN crs).1 (crsLN crs).2)
    (rtcOf (parseR (pBits pp))) st

end

section
variable {a b : ℕ}

theorem support_crs (lam N : ℕ) (crs : List Bool) (h : (scheme a b).setup.InSupport (lam, N) crs) :
    ∃ c : List Bool, c.length = (cS a b).eval (setupCode (lam, N)).length ∧
      crs = encStr (unary lam) ++ encStr (unary N) ++ c.take (KS a b lam N) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc, rfl⟩

theorem crsLN_support (lam N : ℕ) (crs : List Bool) (h : (scheme a b).setup.InSupport (lam, N) crs) :
    crsLN crs = (lam, N) := by
  obtain ⟨c, _, rfl⟩ := support_crs lam N crs h
  exact crsLN_hdr lam N _

theorem bs_lt (B : ℕ) : B < 2 ^ (Nat.size B + 2 - 1) := by
  have := Nat.lt_size_self B
  calc B < 2 ^ Nat.size B := this
    _ ≤ 2 ^ (Nat.size B + 2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The facts about an honest context used by completeness and uniqueness. -/
theorem ctx_facts (hb : 1 ≤ b) (lam N : ℕ) (C : RTC) (hC : (scheme a b).Admissible lam N C) (crs : List Bool)
    (hs : (scheme a b).setup.InSupport (lam, N) crs) :
    crsLN crs = (lam, N) ∧ 0 < dS a b lam N ∧ 1 ≤ wS a b lam N ∧
    Sup (dS a b lam N) (mC (dS a b lam N)) (crsW a b crs) ∧ Sup (dS a b lam N) (mC (dS a b lam N)) (crsV a b crs) ∧
    C.WF ∧ C.size + 2 ≤ L0 (dS a b lam N) ∧
    (Sz (dS a b lam N) (L0 (dS a b lam N) + 4) ^ 9) ^ (3 * C.p + 1) ≤ BS a b lam N ∧
    BS a b lam N < 2 ^ (wS a b lam N - 1) ∧ offs (dS a b lam N) (wS a b lam N) C (C.p + 1) ≤ ℓS a b lam N := by
  obtain ⟨hWF, hp, hN⟩ := hC
  have hLN := crsLN_support lam N crs hs
  have hWs : Sup (dS a b (crsLN crs).1 (crsLN crs).2) (mC (dS a b (crsLN crs).1 (crsLN crs).2)) (crsW a b crs) :=
    crsM_sup _ _
  have hVs : Sup (dS a b (crsLN crs).1 (crsLN crs).2) (mC (dS a b (crsLN crs).1 (crsLN crs).2)) (crsV a b crs) :=
    crsM_sup _ _
  rw [hLN] at hWs hVs
  have hp' : C.p ≤ lam + 1 := by simp only [scheme] at hp; omega
  refine ⟨hLN, dP_pos _ _, by unfold wS; omega, hWs, hVs, hWF, ?_, ?_, bs_lt _, offs_le _ _ _ C hWF hp' hN⟩
  · have := par_L0 (a := a) (b := b) hb (lam + 1) N; unfold dS; omega
  · unfold BS BP; exact Nat.pow_le_pow_right (Nat.one_le_pow _ _ ((Sz_facts (dP_pos _ _) _).2.2.2.2.2)) (by omega)

/-- The honest state after `t` updates. -/
theorem canon_eq (hb : 1 ≤ b) (lam N : ℕ) (C : RTC) (hC : (scheme a b).Admissible lam N C) (crs : List Bool)
    (hs : (scheme a b).setup.InSupport (lam, N) crs) (t : ℕ) (ht : t ≤ 2 ^ C.p) :
    (scheme a b).canon crs ((scheme a b).preprocess crs C) t =
      encS (dS a b lam N) (wS a b lam N) C (ℓS a b lam N) t
        (slotsH (dS a b lam N) (crsW a b crs) (crsV a b crs) C t) := by
  obtain ⟨hLN, hd, hw, hWs, hVs, hWF, hL, hB, hBw, hℓ⟩ := ctx_facts hb lam N C hC crs hs
  induction t with
  | zero =>
    simp only [UUSNARG.canon, Function.iterate_zero, id, scheme, hLN, pBits_enc, rtcOf_parse]
    exact (init_honest _ _ _ hℓ).symm
  | succ t ih =>
    rw [UUSNARG.canon, Function.iterate_succ_apply', ← UUSNARG.canon, ih (by omega)]
    simp only [scheme, hLN, pBits_enc, rtcOf_parse]
    exact updBits_honest hd hw _ _ hWs hVs (crsM_bin _ _) (crsM_bin _ _) _ _ hWF hL hB hBw hℓ t (by omega)

/-- **Completeness.** -/
theorem scheme_complete (hb : 1 ≤ b) : (scheme a b).Complete := by
  intro lam N C hC t ht crs hs
  obtain ⟨hLN, hd, hw, hWs, hVs, hWF, hL, hB, hBw, hℓ⟩ := ctx_facts hb lam N C hC crs hs
  rw [canon_eq hb lam N C hC crs hs t ht, canon_eq hb lam N C hC crs hs _ le_rfl]
  simp only [scheme, hLN, pBits_enc, rtcOf_parse]
  exact ⟨verBits_honest hd hw _ _ hWs hVs (crsM_bin _ _) (crsM_bin _ _) _ _ hWF hL hB hBw hℓ t ht,
    outBits_honest hd hw _ _ hWs hVs (crsM_bin _ _) (crsM_bin _ _) _ _ hWF hL hB hBw⟩

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_wv -/
section

/-! # Corollary 6.16, part 47: the word-level verifier -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.U6P PPADSIS.SubexpSIS.Parse

section
variable (a b : ℕ)

/-- **The verifier as one function of `(crs, pp, t, st)`**, reading the tables of `pp`. -/
def vZ (z : List Bool × List Bool × ℕ × List Bool) : Bool :=
  if (parseR (pBits z.2.1)).1 ≤ (crsLN z.1).1 + 1 then
    verTG (dS a b (crsLN z.1).1 (crsLN z.1).2) (U6.wS a b (crsLN z.1).1 (crsLN z.1).2)
      (cdR (dS a b (crsLN z.1).1 (crsLN z.1).2) (parseR (pBits z.2.1))) (crsW a b z.1) (crsV a b z.1)
      (BS a b (crsLN z.1).1 (crsLN z.1).2) (ℓS a b (crsLN z.1).1 (crsLN z.1).2) z.2.2.1 z.2.2.2
      (DqB (dS a b (crsLN z.1).1 (crsLN z.1).2) (U6.wS a b (crsLN z.1).1 (crsLN z.1).2)
        (cdR (dS a b (crsLN z.1).1 (crsLN z.1).2) (parseR (pBits z.2.1))) (z.2.1.drop (pLen z.2.1)))
      (CuB (dS a b (crsLN z.1).1 (crsLN z.1).2) (U6.wS a b (crsLN z.1).1 (crsLN z.1).2)
        (cdR (dS a b (crsLN z.1).1 (crsLN z.1).2) (parseR (pBits z.2.1))) 0 (z.2.1.drop (pLen z.2.1)))
      (CuB (dS a b (crsLN z.1).1 (crsLN z.1).2) (U6.wS a b (crsLN z.1).1 (crsLN z.1).2)
        (cdR (dS a b (crsLN z.1).1 (crsLN z.1).2) (parseR (pBits z.2.1))) 1 (z.2.1.drop (pLen z.2.1)))
  else false

end

section
variable {a b : ℕ}

theorem pp_parts (crs : List Bool) (C : RTC) :
    pBits ((scheme a b).preprocess crs C) = C.enc ∧
    ((scheme a b).preprocess crs C).drop (pLen ((scheme a b).preprocess crs C)) =
      entsBits (U6.wS a b (crsLN crs).1 (crsLN crs).2)
        (ppTab (dS a b (crsLN crs).1 (crsLN crs).2) (crsW a b crs) (crsV a b crs) (BS a b (crsLN crs).1 (crsLN crs).2) C) := by
  simp only [scheme]
  exact ⟨pBits_enc _ _, drop_enc _ _⟩

/-- **The word-level verifier is the verifier** on honest contexts. -/
theorem vZ_honest (hb : 1 ≤ b) (lam N : ℕ) (C : RTC) (hC : (scheme a b).Admissible lam N C) (crs : List Bool)
    (hs : (scheme a b).setup.InSupport (lam, N) crs) (t : ℕ) (st : List Bool) :
    vZ a b (crs, (scheme a b).preprocess crs C, t, st) =
      (scheme a b).verify crs ((scheme a b).preprocess crs C) t st := by
  obtain ⟨hLN, hd, hw, hWs, hVs, hWF, hL, hB, hBw, hℓ⟩ := ctx_facts hb lam N C hC crs hs
  obtain ⟨e1, e2⟩ := pp_parts (a := a) (b := b) crs C
  have hp : C.p ≤ lam + 1 := by have := hC.2.1; simp only [scheme] at this; omega
  have hrr : parseR C.enc = rRep C := by have := parseR_enc C []; rwa [List.append_nil] at this
  unfold vZ
  simp only [e1, e2, hrr, hLN]
  rw [if_pos (by simp only [rRep]; exact hp), cdR_rRep C hWF hL, ← verT_G]
  simp only [scheme, hLN, pBits_enc, rtcOf_parse]
  exact verT_eq hd _ _ _ _ _ _ _ _ _
    (fun h hh i hi => DqB_honest hd hw _ _ (crsM_bin _ _) (crsM_bin _ _) _ hBw C hWF hL hB h hh i hi)
    (fun h hh c hc => CuB_honest hd hw _ _ (crsM_bin _ _) _ hBw C hB h hh c hc)

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_ppar -/
section

/-! # Corollary 6.16, part 40: the parameters are polynomial-time (from unary `λ, N`) -/

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Parse

theorem enc_nat_len (n : ℕ) : (enc n).length = Nat.size n := by
  show (Nat.bits n).length = _; rw [Nat.size_eq_bits_len]

theorem size_mul_le (m n : ℕ) : Nat.size (m * n) ≤ Nat.size m + Nat.size n := by
  rw [Nat.size_le, pow_add]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  exact Nat.mul_lt_mul'' (Nat.lt_size_self m) (Nat.lt_size_self n)

theorem foldl_pow (x : ℕ) : ∀ n, (List.range n).foldl (fun acc _ => acc * x) 1 = x ^ n
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.foldl_append, foldl_pow x n]; simp [pow_succ]

section
variable {α : Type} [Coding α]

/-- **Powers with a witnessed exponent.** -/
theorem powW_c {β : Type} [Coding β] [Inhabited β] {x k : α → ℕ} (hx : Poly x) (hk : Poly k)
    {L : α → List β} (hL : Poly L) (hb : ∀ a, k a ≤ (L a).length) : Poly (fun a => x a ^ k a) := by
  have e : (fun a => x a ^ k a) = fun a => (List.range (k a)).foldl (fun acc (_ : ℕ) => acc * x a) 1 := by
    funext a; rw [foldl_pow]
  rw [e]
  refine FptBridge.poly_foldl_grow (op := fun a acc (_ : ℕ) => acc * x a)
    (mul_c (Poly.comp Poly.fst Poly.snd) (Poly.comp hx Poly.fst)) (range_bd_c hk hL hb) (const_c 1) 0
    hx.program.sizeBound (fun a g b => ?_)
  rw [enc_nat_len, enc_nat_len]
  have := hx.program.length_bound a
  rw [enc_nat_len] at this
  have := size_mul_le g (x a)
  omega

end

/-! ### The parameters -/

section
variable (a b : ℕ)

/-- `2^{size X}`. -/
theorem pow_size_c {α : Type} [Coding α] {X : α → ℕ} (hX : Poly X) : Poly (fun z => 2 ^ Nat.size (X z)) :=
  powW_c (const_c 2) (Poly.comp ⟨PolyProgram.natAsList⟩ hX |> fun h => len_c h |> fun h => by
      simpa [Nat.size_eq_bits_len] using h)
    (Poly.comp bits_poly hX) (fun z => by simp [Nat.size_eq_bits_len])

theorem tP_eq (lam N : ℕ) : tP a b lam N = (2 ^ Nat.size (lam + N + 2)) ^ 2 * 2 ^ (16 * (a + b + 1)) := by
  unfold tP; rw [uP_def, pow_add, ← pow_mul, mul_comm (Nat.size _) 2]

variable {α : Type} [Coding α] {lam N : α → ℕ} (hl : Poly lam) (hN : Poly N)
include hl hN

theorem tP_c : Poly (fun z => tP a b (lam z) (N z)) := by
  have e : (fun z => tP a b (lam z) (N z)) = fun z => (2 ^ Nat.size (lam z + N z + 2)) ^ 2 * 2 ^ (16 * (a + b + 1)) := by
    funext z; rw [tP_eq]
  rw [e]
  exact mul_c (pow_c 2 (pow_size_c (add_c (add_c hl hN) (const_c 2)))) (const_c _)

theorem nP_c : Poly (fun z => nP a b (lam z) (N z)) := by unfold nP; exact pow_c b (tP_c a b hl hN)
theorem lqP_c : Poly (fun z => lqP a b (lam z) (N z)) := by unfold lqP; exact mul_c (const_c 2) (pow_c a (tP_c a b hl hN))
theorem dP_c : Poly (fun z => dP a b (lam z) (N z)) := by unfold dP; exact mul_c (nP_c a b hl hN) (lqP_c a b hl hN)

theorem L0_c {d : α → ℕ} (hd : Poly d) : Poly (fun z => L0 (d z)) := by unfold L0; exact mul_c (mul_c (const_c 2) hd) hd
theorem mC_c {d : α → ℕ} (hd : Poly d) : Poly (fun z => mC (d z)) := by unfold mC; exact mul_c (L0_c hl hN hd) hd
theorem Sz_c {d K : α → ℕ} (hd : Poly d) (hK : Poly K) : Poly (fun z => Sz (d z) (K z)) := by
  unfold Sz; exact mul_c (mul_c (mul_c (mul_c (const_c 4) (add_c hK (const_c 1))) (L0_c hl hN hd)) hd) (mC_c hl hN hd)

/-- `B` needs a witness of length `≥ 3λ + 1`. -/
theorem BP_c {L : α → List Unit} (hL : Poly L) (hb : ∀ z, 3 * lam z + 1 ≤ (L z).length) :
    Poly (fun z => BP a b (lam z) (N z)) := by
  unfold BP
  have hd := dP_c a b hl hN
  exact powW_c (pow_c 9 (Sz_c hl hN hd (add_c (L0_c hl hN hd) (const_c 4)))) (add_c (mul_c (const_c 3) hl) (const_c 1)) hL hb

end

section
variable (a b : ℕ) {α : Type} [Coding α] {lam N : α → ℕ} (hl : Poly lam) (hN : Poly N)
include hl hN

theorem dS_c : Poly (fun z => dS a b (lam z) (N z)) := dP_c a b (add_c hl (const_c 1)) hN
theorem nS_c : Poly (fun z => nS a b (lam z) (N z)) := nP_c a b (add_c hl (const_c 1)) hN
theorem lqS_c : Poly (fun z => lqS a b (lam z) (N z)) := lqP_c a b (add_c hl (const_c 1)) hN
theorem mS_c : Poly (fun z => mS a b (lam z) (N z)) := mC_c hl hN (dS_c a b hl hN)

theorem BS_c {L : α → List Unit} (hL : Poly L) (hb : ∀ z, 3 * lam z + 4 ≤ (L z).length) :
    Poly (fun z => BS a b (lam z) (N z)) :=
  BP_c a b (add_c hl (const_c 1)) hN hL (fun z => by have := hb z; omega)

theorem wS_c {L : α → List Unit} (hL : Poly L) (hb : ∀ z, 3 * lam z + 4 ≤ (L z).length) :
    Poly (fun z => U6.wS a b (lam z) (N z)) := by
  unfold U6.wS
  have := BS_c a b hl hN hL hb
  have h2 : Poly (fun z => (Nat.bits (BS a b (lam z) (N z))).length) := len_c (Poly.comp bits_poly this)
  simp only [Nat.size_eq_bits_len] at h2 ⊢
  exact add_c h2 (const_c 2)

theorem stepSz_c {d g : α → ℕ} (hd : Poly d) (hg : Poly g) : Poly (fun z => stepSz (d z) (g z)) := by
  unfold stepSz nT nLc rowsG lB
  have hr := mul_c (add_c hg (const_c 1)) (mul_c (L0_c hl hN hd) (mC_c hl hN hd))
  exact add_c (mul_c (mul_c (mul_c (mul_c (mul_c hd hd) hd) hd) hr) hd) (mul_c (mul_c (mul_c hd hd) hr) hd)

theorem ℓS_c {L : α → List Unit} (hL : Poly L) (hb : ∀ z, 3 * lam z + 4 ≤ (L z).length) :
    Poly (fun z => ℓS a b (lam z) (N z)) := by
  unfold ℓS ellB
  have hd := dS_c a b hl hN
  have hw := wS_c a b hl hN hL hb
  have h1 := add_c hl (const_c 1)
  exact mul_c (add_c h1 (const_c 1)) (add_c (add_c (const_c 2) hN)
    (mul_c (mul_c (mul_c (add_c h1 (const_c 1)) (add_c hN (const_c 2))) (stepSz_c hl hN hd (add_c h1 (const_c 1)))) hw))

theorem KS_c : Poly (fun z => KS a b (lam z) (N z)) := by
  unfold KS; exact mul_c (mul_c (mul_c (const_c 2) (nS_c a b hl hN)) (mS_c a b hl hN)) (lqS_c a b hl hN)

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_pv1 -/
section

/-! # Corollary 6.16, part 48: polynomial time, the crs-derived data -/

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Parse

theorem lgetD_c {α β : Type} [Coding α] [Coding β] (a0 : β) {xs : α → List β} {i : α → ℕ}
    (hx : Poly xs) (hi : Poly i) : Poly (fun x => (xs x).getD (i x) a0) := by
  have : (fun x => (xs x).getD (i x) a0) = fun x => (xs x)[i x]?.getD a0 := by
    funext x; rw [List.getD_eq_getElem?_getD]
  rw [this]; exact Poly.list_getD_comp a0 hx hi

theorem bool01_c {α : Type} [Coding α] {f : α → Bool} (hf : Poly f) : Poly (fun x => if f x then (1 : ℤ) else 0) :=
  Poly.ite_prop (eqtrue_c hf) (const_c 1) (const_c 0)

theorem unitmap_c {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β} (hl : Poly l) :
    Poly (fun x => (l x).map (fun _ => ())) :=
  Poly.list_map (f := fun (_ : α) (_ : β) => ()) (const_c ()) hl

/-- A unary witness of length `≥ 3λ + 4`. -/
def wit3 (crs : List Bool) : List Unit := (crs ++ crs ++ crs ++ [true, true, true, true, true, true, true]).map (fun _ => ())

theorem wit3_len (crs : List Bool) : 3 * (crsLN crs).1 + 4 ≤ (wit3 crs).length := by
  unfold wit3 crsLN; have := pCnt_le crs; simp [pBits]; omega

section
variable (a b : ℕ) {α : Type} [Coding α] {crs : α → List Bool} (hc : Poly crs)
include hc

theorem lam_c : Poly (fun z => (crsLN (crs z)).1) := len_c (pBits_c hc)
theorem N_c : Poly (fun z => (crsLN (crs z)).2) := len_c (pBits_c (drop_c hc (pLen_c hc)))

theorem wit3_c : Poly (fun z => wit3 (crs z)) := by
  unfold wit3
  exact unitmap_c (app_c (app_c (app_c hc hc) hc) (const_c _))

theorem dZ_c : Poly (fun z => dS a b (crsLN (crs z)).1 (crsLN (crs z)).2) := dS_c a b (lam_c hc) (N_c hc)
theorem wZ_c : Poly (fun z => U6.wS a b (crsLN (crs z)).1 (crsLN (crs z)).2) :=
  wS_c a b (lam_c hc) (N_c hc) (wit3_c hc) (fun z => wit3_len _)
theorem BZ_c : Poly (fun z => BS a b (crsLN (crs z)).1 (crsLN (crs z)).2) :=
  BS_c a b (lam_c hc) (N_c hc) (wit3_c hc) (fun z => wit3_len _)
theorem ℓZ_c : Poly (fun z => ℓS a b (crsLN (crs z)).1 (crsLN (crs z)).2) :=
  ℓS_c a b (lam_c hc) (N_c hc) (wit3_c hc) (fun z => wit3_len _)
theorem lqZ_c : Poly (fun z => lqS a b (crsLN (crs z)).1 (crsLN (crs z)).2) := lqS_c a b (lam_c hc) (N_c hc)
theorem nZ_c : Poly (fun z => nS a b (crsLN (crs z)).1 (crsLN (crs z)).2) := nS_c a b (lam_c hc) (N_c hc)
theorem mZ_c : Poly (fun z => mS a b (crsLN (crs z)).1 (crsLN (crs z)).2) := mS_c a b (lam_c hc) (N_c hc)

/-- **The crs matrices are polynomial-time**, entrywise. -/
theorem pm_crsM {off : α → ℕ} (ho : Poly off) : PM (fun z => crsM a b (off z) (crs z)) := by
  unfold PM crsM
  have hz : Poly (fun y : α × ℕ × ℕ => crs y.1) := Poly.comp hc pm_z
  have hd := Poly.comp (dZ_c a b hc) pm_z
  have hm := Poly.comp (mZ_c a b hc) pm_z
  have hq := Poly.comp (lqZ_c a b hc) pm_z
  have hbits : Poly (fun y : α × ℕ × ℕ => crsBits (crs y.1)) := by
    unfold crsBits
    exact drop_c hz (add_c (pLen_c hz) (pLen_c (drop_c hz (pLen_c hz))))
  refine Poly.ite_prop (and_c (Poly.nat_lt_comp pm_i hd) (Poly.nat_lt_comp pm_j hm)) (bool01_c (lgetD_c false hbits ?_))
    (const_c 0)
  exact add_c (add_c (Poly.comp ho pm_z) (mul_c (add_c (mul_c (div_c pm_i hq) hm) pm_j) hq))
    (sub_c (sub_c hq (const_c 1)) (mod_c pm_i hq))

theorem pm_crsW : PM (fun z => crsW a b (crs z)) := pm_crsM a b hc (const_c 0)
theorem pm_crsV : PM (fun z => crsV a b (crs z)) := by
  unfold crsV offV
  exact pm_crsM a b hc (mul_c (mul_c (nZ_c a b hc) (mZ_c a b hc)) (lqZ_c a b hc))

end

end PPADSIS.SubexpSIS.U6P

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Parse

theorem pow_size_le (X : ℕ) (hX : 1 ≤ X) : 2 ^ Nat.size X ≤ 2 * X := by
  have hs : 0 < Nat.size X := Nat.size_pos.2 hX
  have : ¬ X < 2 ^ (Nat.size X - 1) := fun h => by
    have := (Nat.size_le).2 h; omega
  calc 2 ^ Nat.size X = 2 * 2 ^ (Nat.size X - 1) := by rw [← pow_succ']; congr 1; omega
    _ ≤ 2 * X := by omega

/-- The constant of the bound on `d`. -/
def K0 (a b : ℕ) : ℕ := 2 * (4 * 2 ^ (16 * (a + b + 1))) ^ (a + b)

theorem dS_le (a b lam N : ℕ) : dS a b lam N ≤ K0 a b * (lam + N + 3) ^ (2 * (a + b)) := by
  have ht : tP a b (lam + 1) N ≤ 4 * 2 ^ (16 * (a + b + 1)) * (lam + N + 3) ^ 2 := by
    rw [tP_eq]
    have := pow_size_le (lam + 1 + N + 2) (by omega)
    have h2 : (2 ^ Nat.size (lam + 1 + N + 2)) ^ 2 ≤ (2 * (lam + N + 3)) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    calc (2 ^ Nat.size (lam + 1 + N + 2)) ^ 2 * 2 ^ (16 * (a + b + 1)) ≤ (2 * (lam + N + 3)) ^ 2 * 2 ^ (16 * (a + b + 1)) :=
          Nat.mul_le_mul_right _ h2
      _ = _ := by ring
  have hd : dS a b lam N = 2 * tP a b (lam + 1) N ^ (a + b) := by
    unfold dS dP nP lqP; ring
  rw [hd, K0]
  calc 2 * tP a b (lam + 1) N ^ (a + b) ≤ 2 * (4 * 2 ^ (16 * (a + b + 1)) * (lam + N + 3) ^ 2) ^ (a + b) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

open Polynomial in
/-- The polynomial `(K0·(2X+5)^{2(a+b)} + 2)^E`. -/
noncomputable def wPoly (a b E : ℕ) : ℕ[X] := (C (K0 a b) * (2 * X + 5) ^ (2 * (a + b)) + 2) ^ E

theorem wPoly_eval (a b E n : ℕ) : (wPoly a b E).eval n = (K0 a b * (2 * n + 5) ^ (2 * (a + b)) + 2) ^ E := by
  simp [wPoly]

/-- **The big witness**: `(d + 2)^E` is at most its length. -/
noncomputable def witE (a b E : ℕ) (crs : List Bool) : List Unit := List.replicate ((wPoly a b E).eval crs.length) ()

theorem witE_c (a b E : ℕ) {α : Type} [Coding α] {crs : α → List Bool} (hc : Poly crs) :
    Poly (fun z => witE a b E (crs z)) := rep_peval_c _ hc

theorem witE_len (a b E : ℕ) (crs : List Bool) :
    (dS a b (crsLN crs).1 (crsLN crs).2 + 2) ^ E ≤ (witE a b E crs).length := by
  rw [witE, List.length_replicate, wPoly_eval]
  apply Nat.pow_le_pow_left
  have h1 := dS_le a b (crsLN crs).1 (crsLN crs).2
  have hl : (crsLN crs).1 + (crsLN crs).2 + 3 ≤ 2 * crs.length + 5 := by
    have h3 : (crs.drop (pLen crs)).length ≤ crs.length := by simp
    unfold crsLN; have := pCnt_le crs; have := pCnt_le (crs.drop (pLen crs)); simp only [pBits, List.length_map,
      List.length_range]; omega
  have := Nat.pow_le_pow_left hl (2 * (a + b))
  have := Nat.mul_le_mul_left (K0 a b) this
  omega

theorem lam_le_d (a b : ℕ) (hb : 1 ≤ b) (crs : List Bool) : (crsLN crs).1 + 3 ≤ dS a b (crsLN crs).1 (crsLN crs).2 := by
  have ht : 2 ^ 16 ≤ tP a b ((crsLN crs).1 + 1) (crsLN crs).2 := by
    unfold tP; exact Nat.pow_le_pow_right (by norm_num) (by rw [uP_def]; omega)
  have hX : (crsLN crs).1 + 3 ≤ tP a b ((crsLN crs).1 + 1) (crsLN crs).2 := by
    rw [tP_eq]
    have := Nat.lt_size_self ((crsLN crs).1 + 1 + (crsLN crs).2 + 2)
    have h1 : 1 ≤ 2 ^ (16 * (a + b + 1)) := Nat.one_le_two_pow
    nlinarith [Nat.one_le_two_pow (n := Nat.size ((crsLN crs).1 + 1 + (crsLN crs).2 + 2))]
  have hd : dS a b (crsLN crs).1 (crsLN crs).2 = 2 * tP a b ((crsLN crs).1 + 1) (crsLN crs).2 ^ (a + b) := by
    unfold dS dP nP lqP; ring
  have h0 : 0 < a + b := by omega
  rw [hd]
  calc (crsLN crs).1 + 3 ≤ tP a b ((crsLN crs).1 + 1) (crsLN crs).2 := hX
    _ ≤ tP a b ((crsLN crs).1 + 1) (crsLN crs).2 ^ (a + b) := Nat.le_self_pow (by omega) _
    _ ≤ _ := by omega

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_pv2 -/
section

/-! # Corollary 6.16, part 49: polynomial time, the circuit data and the state layout -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

/-- The circuit parsed from `pp`, clamped to `p ≤ λ + 1`. -/
def rrC (crs pp : List Bool) : RR :=
  if (parseR (pBits pp)).1 ≤ (crsLN crs).1 + 1 then parseR (pBits pp) else (0, (0, [], []), [])

theorem rrC_p (crs pp : List Bool) : (rrC crs pp).1 ≤ (crsLN crs).1 + 1 := by
  unfold rrC; split_ifs with h
  · exact h
  · simp

section
variable (d w : ℕ) (rr : RR)

def lvC (h : ℕ) : List (Step × ℕ) := levsMR (L0 d) rr (min h rr.1)
def slotLenC (h : ℕ) : ℕ := 1 + widthR rr h + nodeSz d (lvC d rr h) * w
def offsC (h : ℕ) : ℕ := rr.1 + 1 + ∑ h' ∈ range (min h (rr.1 + 1)), slotLenC d w rr (min h' rr.1)

end

theorem sum_list_range (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ l ∈ range n, f l := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem offsG_eq (d w : ℕ) (rr : RR) (h : ℕ) (hh : h ≤ rr.1 + 1) : offsG d w (cdR d rr) h = offsC d w rr h := by
  unfold offsG offsC
  simp only [cdR]
  rw [sum_list_range, min_eq_left hh]
  congr 1
  refine sum_congr rfl (fun h' hh' => ?_)
  rw [mem_range] at hh'
  rw [min_eq_left (show h' ≤ rr.1 by omega)]
  unfold slotLenG slotLenC lvC
  simp only
  rw [min_eq_left (show h' ≤ rr.1 by omega)]

end PPADSIS.SubexpSIS.U6

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Parse

section
variable {α : Type} [Coding α]

theorem natsum_list_c {β : Type} [Coding β] [Inhabited β] {l : α → List β} (hl : Poly l) {f : α → β → ℕ}
    (hf : Poly (fun y : α × β => f y.1 y.2)) : Poly (fun x => ((l x).map (f x)).sum) := by
  have e : (fun x => ((l x).map (f x)).sum) =
      fun x => (∑ i ∈ range (l x).length, ((f x ((l x).getD i default) : ℕ) : ℤ)).natAbs := by
    funext x
    rw [← Nat.cast_sum, Int.natAbs_natCast]
    have : ∀ L : List β, (L.map (f x)).sum = ∑ i ∈ range L.length, f x (L.getD i default) := by
      intro L
      rw [← sum_list_range]
      congr 1
      apply List.ext_getElem (by simp)
      intro n h1 h2
      simp only [List.length_map] at h1
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    exact this _
  rw [e]
  exact inatAbs_c (sum_range_c (f := fun p : α × ℕ => ((f p.1 ((l p.1).getD p.2 default) : ℕ) : ℤ))
    (iofNat_c (Poly.comp hf (Poly.pair Poly.fst (lgetD_c default (Poly.comp hl Poly.fst) Poly.snd))))
    (len_c hl) (unitmap_c hl) (fun x => by simp))

theorem natsum_range_c {f : α × ℕ → ℕ} (hf : Poly f) {n : α → ℕ} (hn : Poly n) {L : α → List Unit} (hL : Poly L)
    (hb : ∀ a, n a ≤ (L a).length) : Poly (fun a => ∑ l ∈ range (n a), f (a, l)) := by
  have e : (fun a => ∑ l ∈ range (n a), f (a, l)) = fun a => (∑ l ∈ range (n a), ((f (a, l) : ℕ) : ℤ)).natAbs := by
    funext a; rw [← Nat.cast_sum, Int.natAbs_natCast]
  rw [e]
  exact inatAbs_c (sum_range_c (iofNat_c hf) hn hL hb)

end

section
variable (a b : ℕ) (hb : 1 ≤ b) {α : Type} [Coding α] [Inhabited α] {crs pp : α → List Bool} (hc : Poly crs)
  (hp : Poly pp)
include hc hp

theorem rrC_c : Poly (fun z => rrC (crs z) (pp z)) := by
  unfold rrC
  have hr := Poly.comp parseR_poly (pBits_c hp)
  exact Poly.ite_prop (Poly.nat_le_comp (Poly.comp Poly.fst hr) (add_c (lam_c hc) (const_c 1))) hr (const_c ((0, (0, [], []), []) : RR))

end

section
variable (a b : ℕ) {α : Type} [Coding α] {crs : α → List Bool} (hc : Poly crs)
include hc

/-- A unary list of length exactly `L0 d`. -/
noncomputable def LwZ (crs : List Bool) : List Unit := (witE a b 3 crs).take (L0 (dS a b (crsLN crs).1 (crsLN crs).2))

theorem LwZ_c : Poly (fun z => LwZ a b (crs z)) :=
  take_c (witE_c a b 3 hc) (L0_c (lam_c hc) (N_c hc) (dZ_c a b hc))

end

theorem LwZ_len (a b : ℕ) (crs : List Bool) : (LwZ a b crs).length = L0 (dS a b (crsLN crs).1 (crsLN crs).2) := by
  unfold LwZ
  rw [List.length_take, min_eq_left]
  refine le_trans ?_ (witE_len a b 3 crs)
  unfold L0
  set D := dS a b (crsLN crs).1 (crsLN crs).2
  calc 2 * D * D ≤ (D + 2) * (D + 2) * 2 := by nlinarith
    _ ≤ (D + 2) * (D + 2) * (D + 2) := Nat.mul_le_mul_left _ (by omega)
    _ = (D + 2) ^ 3 := by ring

section
variable (a b : ℕ) (hb : 1 ≤ b) {α : Type} [Coding α] [Inhabited α] {crs pp : α → List Bool} (hc : Poly crs)
  (hp : Poly pp)
include hb hc hp

theorem lvC_c : Poly (fun y : α × ℕ => lvC (dS a b (crsLN (crs y.1)).1 (crsLN (crs y.1)).2) (rrC (crs y.1) (pp y.1)) y.2) := by
  have hrr := Poly.comp (rrC_c hc hp) (Poly.fst (α := α) (β := ℕ))
  have hL := Poly.comp (LwZ_c a b hc) (Poly.fst (α := α) (β := ℕ))
  have := poly_levsMR hL hrr (min_c Poly.snd (Poly.comp Poly.fst hrr))
  have e : (fun y : α × ℕ => lvC (dS a b (crsLN (crs y.1)).1 (crsLN (crs y.1)).2) (rrC (crs y.1) (pp y.1)) y.2) =
      fun y => levsMR (LwZ a b (crs y.1)).length (rrC (crs y.1) (pp y.1))
        (min (min y.2 (rrC (crs y.1) (pp y.1)).1) (LwZ a b (crs y.1)).length) := by
    funext y
    unfold lvC
    have h1 := rrC_p (crs y.1) (pp y.1)
    have h2 := lam_le_d a b hb (crs y.1)
    have h3 : dS a b (crsLN (crs y.1)).1 (crsLN (crs y.1)).2 ≤ L0 (dS a b (crsLN (crs y.1)).1 (crsLN (crs y.1)).2) := by
      unfold L0; nlinarith
    have h4 : min (min y.2 (rrC (crs y.1) (pp y.1)).1) (LwZ a b (crs y.1)).length = min y.2 (rrC (crs y.1) (pp y.1)).1 := by
      rw [LwZ_len]; have := min_le_right y.2 (rrC (crs y.1) (pp y.1)).1; omega
    rw [h4, LwZ_len]
  rw [e]; exact this

theorem slotLenC_c : Poly (fun y : α × ℕ => slotLenC (dS a b (crsLN (crs y.1)).1 (crsLN (crs y.1)).2)
    (U6.wS a b (crsLN (crs y.1)).1 (crsLN (crs y.1)).2) (rrC (crs y.1) (pp y.1)) y.2) := by
  unfold slotLenC nodeSz
  have hc1 : Poly (fun y : α × ℕ => crs y.1) := Poly.comp hc Poly.fst
  have hrr : Poly (fun y : α × ℕ => rrC (crs y.1) (pp y.1)) := Poly.comp (rrC_c hc hp) Poly.fst
  have hw : Poly (fun y : α × ℕ => U6.wS a b (crsLN (crs y.1)).1 (crsLN (crs y.1)).2) := wZ_c a b hc1
  have hc2 : Poly (fun q : (α × ℕ) × (Step × ℕ) => crs q.1.1) :=
    Poly.comp (f := fun y : α × ℕ => crs y.1) (g := (Prod.fst : (α × ℕ) × (Step × ℕ) → α × ℕ)) hc1 Poly.fst
  have hst : Poly (fun q : (α × ℕ) × (Step × ℕ) => stepSz (dS a b (crsLN (crs q.1.1)).1 (crsLN (crs q.1.1)).2)
      (q.2.1.1 + q.2.2)) :=
    stepSz_c (lam_c hc2) (N_c hc2) (dZ_c a b hc2)
      (add_c (Poly.comp Poly.fst (Poly.comp Poly.fst Poly.snd)) (Poly.comp Poly.snd Poly.snd))
  have hsum := natsum_list_c (f := fun (y : α × ℕ) (sm : Step × ℕ) =>
    stepSz (dS a b (crsLN (crs y.1)).1 (crsLN (crs y.1)).2) (sm.1.1 + sm.2)) (lvC_c a b hb hc hp) hst
  exact add_c (add_c (const_c 1) (poly_widthR hrr Poly.snd)) (mul_c hsum hw)

theorem offsC_c : Poly (fun y : α × ℕ => offsC (dS a b (crsLN (crs y.1)).1 (crsLN (crs y.1)).2)
    (U6.wS a b (crsLN (crs y.1)).1 (crsLN (crs y.1)).2) (rrC (crs y.1) (pp y.1)) y.2) := by
  unfold offsC
  have hrr : Poly (fun y : α × ℕ => rrC (crs y.1) (pp y.1)) := Poly.comp (rrC_c hc hp) Poly.fst
  have hp1 : Poly (fun y : α × ℕ => (rrC (crs y.1) (pp y.1)).1) := Poly.comp Poly.fst hrr
  have hsl := slotLenC_c a b hb hc hp
  have hf : Poly (fun q : (α × ℕ) × ℕ => slotLenC (dS a b (crsLN (crs q.1.1)).1 (crsLN (crs q.1.1)).2)
      (U6.wS a b (crsLN (crs q.1.1)).1 (crsLN (crs q.1.1)).2) (rrC (crs q.1.1) (pp q.1.1))
      (min q.2 (rrC (crs q.1.1) (pp q.1.1)).1)) :=
    Poly.comp hsl (Poly.pair (Poly.comp Poly.fst Poly.fst) (min_c Poly.snd (Poly.comp hp1 Poly.fst)))
  have hn : Poly (fun y : α × ℕ => min y.2 ((rrC (crs y.1) (pp y.1)).1 + 1)) := min_c Poly.snd (add_c hp1 (const_c 1))
  have hW : Poly (fun y : α × ℕ => wit3 (crs y.1)) := wit3_c (Poly.comp hc Poly.fst)
  have hb' : ∀ y : α × ℕ, min y.2 ((rrC (crs y.1) (pp y.1)).1 + 1) ≤ (wit3 (crs y.1)).length := by
    intro y
    have := rrC_p (crs y.1) (pp y.1)
    have := wit3_len (crs y.1)
    have := min_le_right y.2 ((rrC (crs y.1) (pp y.1)).1 + 1)
    omega
  exact add_c (add_c hp1 (const_c 1)) (natsum_range_c hf hn hW hb')

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_vc -/
section

/-! # Corollary 6.16, part 50: the clamped verifier -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

section
variable (d w : ℕ) (rr : RR)

def stepOffC (h i : ℕ) : ℕ := offsC d w rr h + 1 + widthR rr h + preSz d (lvC d rr h) i * w

def πAC (st : List Bool) (h i : ℕ) : LPf :=
  ⟨fun r μ ν ρ j => if r < d * d ∧ μ < d ∧ ν < d ∧ ρ < rowsG d (gOf ((lvC d rr h).getD i dSM)) ∧ j < d then
      accE w st (stepOffC d w rr h i + ((((r * d + μ) * d + ν) * rowsG d (gOf ((lvC d rr h).getD i dSM)) + ρ) * d + j) * w)
    else 0,
   fun r ρ j => if r < d * d ∧ ρ < rowsG d (gOf ((lvC d rr h).getD i dSM)) ∧ j < d then
      accE w st (stepOffC d w rr h i + (nT d (gOf ((lvC d rr h).getD i dSM)) +
        (r * rowsG d (gOf ((lvC d rr h).getD i dSM)) + ρ) * d + j) * w)
    else 0⟩

def bodyC (W V : Mat) (B t : ℕ) (st : List Bool) (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat) (U P : ℕ → ℕ → Mat) (h : ℕ) : Bool :=
  if st.getD (offsC d w rr h) false then
    bit t h && chainBf d W V B (icomT rr.1 U P (t / 2 ^ h - 1) h) (Dq h) (lvC d rr h) (πAC d w rr st h)
      (bcom d W (ew ((st.drop (offsC d w rr h + 1)).take (widthR rr h))))
  else !bit t h

def fmtOKC (ℓ : ℕ) (st : List Bool) : Bool :=
  decide (st.length = ℓ) && decide (offsC d w rr (rr.1 + 1) ≤ ℓ) &&
  (List.range (rr.1 + 1)).all (fun h => slotFmt ((st.drop (offsC d w rr (min h rr.1))).take (slotLenC d w rr (min h rr.1)))) &&
  (st.drop (offsC d w rr (rr.1 + 1))).all (fun b => !b)

/-- **The clamped verifier.** -/
def verC (W V : Mat) (B ℓ t : ℕ) (st : List Bool) (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat) (U P : ℕ → ℕ → Mat) : Bool :=
  fmtOKC d w rr ℓ st && decide (valBE (st.take (rr.1 + 1)) = t) && decide (t ≤ 2 ^ rr.1) &&
  (List.range (rr.1 + 1)).all (fun h => bodyC d w rr W V B t st Dq U P (min h rr.1))

end

theorem lvC_eq (d : ℕ) (rr : RR) (h : ℕ) (hh : h ≤ rr.1) : lvC d rr h = (cdR d rr).lv h := by
  unfold lvC cdR; simp only; rw [min_eq_left hh]

theorem slotLenC_eq (d w : ℕ) (rr : RR) (h : ℕ) (hh : h ≤ rr.1) : slotLenC d w rr h = slotLenG d w (cdR d rr) h := by
  unfold slotLenC slotLenG; rw [lvC_eq d rr h hh]; rfl

theorem verC_eq (d w : ℕ) (rr : RR) (W V : Mat) (B ℓ t : ℕ) (st : List Bool) (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat)
    (U P : ℕ → ℕ → Mat) : verTG d w (cdR d rr) W V B ℓ t st Dq U P = verC d w rr W V B ℓ t st Dq U P := by
  have hp : (cdR d rr).p = rr.1 := rfl
  have hf : ((List.range (rr.1 + 1)).all fun h =>
        slotFmt (List.take (slotLenG d w (cdR d rr) h) (List.drop (offsG d w (cdR d rr) h) st))) =
      ((List.range (rr.1 + 1)).all fun h =>
        slotFmt (List.take (slotLenC d w rr (min h rr.1)) (List.drop (offsC d w rr (min h rr.1)) st))) := by
    refine all_congr' (fun h hh => ?_)
    rw [List.mem_range] at hh
    rw [min_eq_left (show h ≤ rr.1 by omega), offsG_eq d w rr _ (by omega), slotLenC_eq d w rr h (by omega)]
  have hb : ((List.range (rr.1 + 1)).all fun h =>
      if st.getD (offsG d w (cdR d rr) h) false = true then
        bit t h &&
          chainBf d W V B (icomT rr.1 U P (t / 2 ^ h - 1) h) (Dq h) ((cdR d rr).lv h) (πAG d w (cdR d rr) st h)
            (bcom d W (ew (List.take ((cdR d rr).wid h) (List.drop (offsG d w (cdR d rr) h + 1) st))))
      else !bit t h) = (List.range (rr.1 + 1)).all (fun h => bodyC d w rr W V B t st Dq U P (min h rr.1)) := by
    refine all_congr' (fun h hh => ?_)
    rw [List.mem_range] at hh
    rw [min_eq_left (show h ≤ rr.1 by omega)]
    unfold bodyC
    rw [offsG_eq d w rr _ (by omega), lvC_eq d rr h (by omega)]
    have hπ : πAC d w rr st h = πAG d w (cdR d rr) st h := by
      funext i
      unfold πAC πAG stepOffC stepOffG
      rw [offsG_eq d w rr _ (by omega), lvC_eq d rr h (by omega)]
      rfl
    rw [hπ]
    rfl
  unfold verTG verC fmtOKG fmtOKC decTG
  rw [hp, offsG_eq d w rr _ le_rfl, hf, hb]

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_pv3 -/
section

/-! # Corollary 6.16, part 51: polynomial time, the readers -/

namespace PPADSIS.SubexpSIS.U6

open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

section
variable (a b : ℕ)
def dC (crs : List Bool) : ℕ := dS a b (crsLN crs).1 (crsLN crs).2
def wC (crs : List Bool) : ℕ := U6.wS a b (crsLN crs).1 (crsLN crs).2
def BC (crs : List Bool) : ℕ := BS a b (crsLN crs).1 (crsLN crs).2
def ℓC (crs : List Bool) : ℕ := ℓS a b (crsLN crs).1 (crsLN crs).2
def ppB (pp : List Bool) : List Bool := pp.drop (pLen pp)
def DC (crs pp : List Bool) : CD := cdR (dC a b crs) (rrC crs pp)
end

theorem wC_sub (a b : ℕ) (crs : List Bool) : wC a b crs - 1 = Nat.size (BC a b crs) + 1 := by
  unfold wC BC U6.wS; omega

end PPADSIS.SubexpSIS.U6

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Parse

section
variable (a b : ℕ) {α : Type} [Coding α] {crs : α → List Bool} (hc : Poly crs)
include hc

theorem dC_c : Poly (fun z => dC a b (crs z)) := dZ_c a b hc
theorem wC_c : Poly (fun z => wC a b (crs z)) := wZ_c a b hc
theorem BC_c : Poly (fun z => BC a b (crs z)) := BZ_c a b hc
theorem ℓC_c : Poly (fun z => ℓC a b (crs z)) := ℓZ_c a b hc

theorem pow2w_c : Poly (fun z => ((2 : ℤ) ^ (wC a b (crs z) - 1))) := by
  have e : (fun z => ((2 : ℤ) ^ (wC a b (crs z) - 1))) = fun z => (((2 * 2 ^ Nat.size (BC a b (crs z)) : ℕ)) : ℤ) := by
    funext z; rw [wC_sub]; push_cast; ring
  rw [e]; exact iofNat_c (mul_c (const_c 2) (pow_size_c (BC_c a b hc)))

/-- **Reading an entry** of a bit string is polynomial-time. -/
theorem accE_c {L : α → List Bool} (hL : Poly L) {o : α → ℕ} (ho : Poly o) :
    Poly (fun z => accE (wC a b (crs z)) (L z) (o z)) := by
  unfold accE decI
  exact isub_c (iofNat_c (valBE_c (take_c (drop_c hL ho) (wC_c a b hc)))) (pow2w_c a b hc)

end

theorem sizeR_c {α : Type} [Coding α] {rr : α → RR} (hrr : Poly rr) : Poly (fun z => sizeR (rr z)) := by
  unfold sizeR
  have h1 : Poly (fun z => (rr z).2.1) := Poly.comp Poly.fst (Poly.comp Poly.snd hrr)
  exact add_c (add_c (Poly.comp Poly.fst h1) (len_c (Poly.comp Poly.fst (Poly.comp Poly.snd h1))))
    (natsum_list_c (Poly.comp Poly.snd (Poly.comp Poly.snd hrr))
      (f := fun (_ : α) (cr : CR) => cr.1 + cr.2.1.length)
      (add_c (Poly.comp Poly.fst Poly.snd) (len_c (Poly.comp Poly.fst (Poly.comp Poly.snd Poly.snd)))))

section
variable (a b : ℕ) {α : Type} [Coding α] [Inhabited α] {crs pp : α → List Bool} (hc : Poly crs) (hp : Poly pp)
include hc hp

theorem rrZ_c : Poly (fun z => rrC (crs z) (pp z)) := rrC_c hc hp
theorem pZ_c : Poly (fun z => (rrC (crs z) (pp z)).1) := Poly.comp Poly.fst (rrC_c hc hp)
theorem ppB_c : Poly (fun z => ppB (pp z)) := by unfold ppB; exact drop_c hp (pLen_c hp)
theorem SSG_c : Poly (fun z => SSG (DC a b (crs z) (pp z))) := by
  unfold SSG DC cdR
  exact mul_c (add_c (pZ_c hc hp) (const_c 1)) (add_c (sizeR_c (rrC_c hc hp)) (const_c 2))

/-- The digest reader is polynomial-time. -/
theorem pt_DqB {h i : α → ℕ} (hh : Poly h) (hi : Poly i) :
    PT3 (fun z => DqB (dC a b (crs z)) (wC a b (crs z)) (DC a b (crs z) (pp z)) (ppB (pp z)) (h z) (i z)) := by
  unfold PT3 PM DqB
  have hz : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.1) := Poly.comp Poly.fst Poly.fst
  have hd : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => dC a b (crs y.1.1)) := dC_c a b (Poly.comp hc hz)
  have hr : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.2.1) := Poly.comp Poly.fst (Poly.comp Poly.snd Poly.fst)
  have hμ : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.2.2.1) :=
    Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst))
  have hν : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.2.2.2) :=
    Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst))
  have hρ : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.2.1) := Poly.comp Poly.fst Poly.snd
  have hj : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.2.2) := Poly.comp Poly.snd Poly.snd
  have hidx : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => idx5 (dC a b (crs y.1.1)) y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2.1 y.2.2) := by
    unfold idx5
    exact add_c (mul_c (add_c (mul_c (add_c (mul_c (add_c (mul_c hr hd) hμ) hd) hν) hd) hρ) hd) hj
  have hE5 : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => E5 (dC a b (crs y.1.1))) := by
    unfold E5; exact mul_c (mul_c (mul_c (mul_c (mul_c hd hd) hd) hd) hd) hd
  have hoff := mul_c (add_c (mul_c (add_c (mul_c (Poly.comp hh hz) (Poly.comp (SSG_c a b hc hp) hz)) (Poly.comp hi hz)) hE5)
    hidx) (wC_c a b (Poly.comp hc hz))
  refine Poly.ite_prop (and_c (Poly.nat_lt_comp hr (mul_c hd hd)) (and_c (Poly.nat_lt_comp hμ hd)
    (and_c (Poly.nat_lt_comp hν hd) (and_c (Poly.nat_lt_comp hρ hd) (Poly.nat_lt_comp hj hd)))))
    (accE_c a b (Poly.comp hc hz) (Poly.comp (ppB_c hc hp) hz) hoff) (const_c 0)

/-- The commitment-table readers are polynomial-time. -/
theorem pm_CuB (s : ℕ) {h c : α → ℕ} (hh : Poly h) (hcc : Poly c) :
    PM (fun z => CuB (dC a b (crs z)) (wC a b (crs z)) (DC a b (crs z) (pp z)) s (ppB (pp z)) (h z) (c z)) := by
  unfold PM CuB
  have hz : Poly (fun y : α × ℕ × ℕ => crs y.1) := Poly.comp hc pm_z
  have hd : Poly (fun y : α × ℕ × ℕ => dC a b (crs y.1)) := dC_c a b hz
  have hp1 : Poly (fun y : α × ℕ × ℕ => (rrC (crs y.1) (pp y.1)).1) :=
    Poly.comp (g := fun y : α × ℕ × ℕ => y.1) (pZ_c hc hp) pm_z
  have hc1 : Poly (fun y : α × ℕ × ℕ => c y.1) := Poly.comp hcc pm_z
  have hE5 : Poly (fun y : α × ℕ × ℕ => E5 (dC a b (crs y.1))) := by
    unfold E5; exact mul_c (mul_c (mul_c (mul_c (mul_c hd hd) hd) hd) hd) hd
  have hEU : Poly (fun y : α × ℕ × ℕ => EU (dC a b (crs y.1)) (rrC (crs y.1) (pp y.1)).1) := by
    unfold EU; exact mul_c (mul_c (mul_c (const_c 2) (add_c hp1 (const_c 1))) hd) hd
  have hidx : Poly (fun y : α × ℕ × ℕ => cuIdx (dC a b (crs y.1)) (rrC (crs y.1) (pp y.1)).1 s (c y.1) y.2.1 y.2.2) := by
    unfold cuIdx
    exact add_c (mul_c (add_c (mul_c (add_c (mul_c (const_c s) (add_c hp1 (const_c 1))) hc1) hd) pm_i) hd) pm_j
  have hoff := mul_c (add_c (add_c (mul_c (mul_c (add_c hp1 (const_c 1)) (Poly.comp (SSG_c a b hc hp) pm_z)) hE5)
    (mul_c (Poly.comp hh pm_z) hEU)) hidx) (wC_c a b hz)
  exact Poly.ite_prop (and_c (Poly.nat_lt_comp hc1 (add_c hp1 (const_c 1))) (and_c (Poly.nat_lt_comp pm_i hd)
    (Poly.nat_lt_comp pm_j hd))) (accE_c a b hz (Poly.comp (ppB_c hc hp) pm_z) hoff) (const_c 0)

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_pv4 -/
section

/-! # Corollary 6.16, part 52: polynomial time, the pieces of the chain check -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

theorem levR_a (L : ℕ) (rr : RR) (k : ℕ) : ∀ s ∈ levR L rr k, s.1 ≤ 1 := by
  intro s hs
  unfold levR at hs
  split_ifs at hs
  · simp only [List.mem_map] at hs; obtain ⟨l, _, rfl⟩ := hs; simp
  · simp only [List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨l, _, rfl⟩ <;> simp

theorem lvC_g (d : ℕ) (rr : RR) (h i : ℕ) : gOf ((lvC d rr h).getD i dSM) ≤ min h rr.1 + 1 := by
  rw [List.getD_eq_getElem?_getD]
  rcases hget : (lvC d rr h)[i]? with _ | sm
  · simp [gOf]
  · have hm : sm ∈ lvC d rr h := List.mem_of_getElem? hget
    simp only [Option.getD_some]
    unfold lvC levsMR at hm
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hm
    obtain ⟨k, hk, s, hs, rfl⟩ := hm
    have := levR_a _ _ _ s hs
    unfold gOf; simp only; omega

theorem bit_bits (K e : ℕ) : decide (K / 2 ^ e % 2 = 1) = (Nat.bits K).getD e false := by
  rw [← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rfl

theorem bit_eq_bits (t h : ℕ) : bit t h = (Nat.bits t).getD h false := bit_bits t h

end PPADSIS.SubexpSIS.U6

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Parse

section
variable {α : Type} [Coding α]

theorem pv_ew {ws : α → List Bool} (hws : Poly ws) : PV (fun z => ew (ws z)) := by
  unfold PV ew
  have hw : Poly (fun y : α × ℕ => ws y.1) := Poly.comp hws Poly.fst
  exact Poly.ite_prop (Poly.nat_eq_comp Poly.snd (const_c 0)) (const_c 1)
    (Poly.ite_prop (Poly.nat_le_comp Poly.snd (len_c hw))
      (bool01_c (lgetD_c false hw (sub_c Poly.snd (const_c 1)))) (const_c 0))

theorem bit_c {t h : α → ℕ} (ht : Poly t) (hh : Poly h) : Poly (fun z => bit (t z) (h z)) := by
  have e : (fun z => bit (t z) (h z)) = fun z => (Nat.bits (t z)).getD (h z) false := by
    funext z; exact bit_eq_bits _ _
  rw [e]; exact lgetD_c false (Poly.comp bits_poly ht) hh

theorem divbit_c {K e : α → ℕ} (hK : Poly K) (he : Poly e) : Poly (fun z => decide (K z / 2 ^ e z % 2 = 1)) := by
  have := bit_c hK he
  unfold bit at this; exact this

theorem preSz_c (d : α → ℕ) (hd : Poly d) {ss : α → List (Step × ℕ)} (hss : Poly ss) {i : α → ℕ} (hi : Poly i) :
    Poly (fun z => preSz (d z) (ss z) (i z)) := by
  unfold preSz
  have hd' : Poly (fun y : α × (Step × ℕ) => d y.1) := Poly.comp hd Poly.fst
  have h1 : Poly (fun y : α × (Step × ℕ) => y.2.1.1) :=
    Poly.comp (f := fun s : Step × ℕ => s.1.1) (g := Prod.snd) (Poly.comp Poly.fst Poly.fst) Poly.snd
  have h2 : Poly (fun y : α × (Step × ℕ) => y.2.2) :=
    Poly.comp (f := fun s : Step × ℕ => s.2) (g := Prod.snd) Poly.snd Poly.snd
  exact natsum_list_c (f := fun (z : α) (sm : Step × ℕ) => stepSz (d z) (sm.1.1 + sm.2)) (take_c hss hi)
    (stepSz_c hd' hd' hd' (add_c h1 h2))

theorem rowsG_c {d g : α → ℕ} (hd : Poly d) (hg : Poly g) : Poly (fun z => rowsG (d z) (g z)) := by
  unfold rowsG lB; exact mul_c (add_c hg (const_c 1)) (mul_c (L0_c hd hd hd) (mC_c hd hd hd))

end

section
variable (a b : ℕ) (hb : 1 ≤ b) {α : Type} [Coding α] [Inhabited α] {crs pp st : α → List Bool} (hc : Poly crs)
  (hp : Poly pp) (hs : Poly st) {h i : α → ℕ} (hh : Poly h) (hi : Poly i)
include hb hc hp hh

theorem lvZ_c : Poly (fun z => lvC (dC a b (crs z)) (rrC (crs z) (pp z)) (h z)) :=
  Poly.comp (f := fun y : α × ℕ => lvC (dS a b (crsLN (crs y.1)).1 (crsLN (crs y.1)).2) (rrC (crs y.1) (pp y.1)) y.2)
    (g := fun z => (z, h z)) (lvC_c a b hb hc hp) (Poly.pair Poly.identity hh)

include hi in
theorem gZ_c : Poly (fun z => gOf ((lvC (dC a b (crs z)) (rrC (crs z) (pp z)) (h z)).getD (i z) dSM)) := by
  unfold gOf
  have := lgetD_c dSM (lvZ_c a b hb hc hp hh) hi
  exact add_c (Poly.comp Poly.fst (Poly.comp Poly.fst this)) (Poly.comp Poly.snd this)

theorem offsZ_c : Poly (fun z => offsC (dC a b (crs z)) (wC a b (crs z)) (rrC (crs z) (pp z)) (h z)) :=
  Poly.comp (f := fun y : α × ℕ => offsC (dS a b (crsLN (crs y.1)).1 (crsLN (crs y.1)).2)
      (U6.wS a b (crsLN (crs y.1)).1 (crsLN (crs y.1)).2) (rrC (crs y.1) (pp y.1)) y.2)
    (g := fun z => (z, h z)) (offsC_c a b hb hc hp) (Poly.pair Poly.identity hh)

include hi in
theorem stepOffZ_c : Poly (fun z => stepOffC (dC a b (crs z)) (wC a b (crs z)) (rrC (crs z) (pp z)) (h z) (i z)) := by
  unfold stepOffC
  exact add_c (add_c (add_c (offsZ_c a b hb hc hp hh) (const_c 1)) (poly_widthR (rrC_c hc hp) hh))
    (mul_c (preSz_c _ (dC_c a b hc) (lvZ_c a b hb hc hp hh) hi) (wC_c a b hc))

include hs hi in
/-- The `T` table of the accessor. -/
theorem pt_πT : PT3 (fun z => (πAC (dC a b (crs z)) (wC a b (crs z)) (rrC (crs z) (pp z)) (st z) (h z) (i z)).T) := by
  unfold PT3 PM πAC
  have hz : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.1) := Poly.comp Poly.fst Poly.fst
  have hd : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => dC a b (crs y.1.1)) := dC_c a b (Poly.comp hc hz)
  have hr : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.2.1) := Poly.comp Poly.fst (Poly.comp Poly.snd Poly.fst)
  have hμ : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.2.2.1) :=
    Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst))
  have hν : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.2.2.2) :=
    Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst))
  have hρ : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.2.1) := Poly.comp Poly.fst Poly.snd
  have hj : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.2.2) := Poly.comp Poly.snd Poly.snd
  have hg := Poly.comp (gZ_c a b hb hc hp hh hi) hz
  have hR := rowsG_c hd hg
  have hoff := add_c (Poly.comp (stepOffZ_c a b hb hc hp hh hi) hz)
    (mul_c (add_c (mul_c (add_c (mul_c (add_c (mul_c (add_c (mul_c hr hd) hμ) hd) hν) hR) hρ) hd) hj) (wC_c a b (Poly.comp hc hz)))
  exact Poly.ite_prop (and_c (Poly.nat_lt_comp hr (mul_c hd hd)) (and_c (Poly.nat_lt_comp hμ hd)
    (and_c (Poly.nat_lt_comp hν hd) (and_c (Poly.nat_lt_comp hρ hR) (Poly.nat_lt_comp hj hd)))))
    (accE_c a b (Poly.comp hc hz) (Poly.comp hs hz) hoff) (const_c 0)

include hs hi in
/-- The `L` table of the accessor. -/
theorem pt_πL : PT1 (fun z => (πAC (dC a b (crs z)) (wC a b (crs z)) (rrC (crs z) (pp z)) (st z) (h z) (i z)).L) := by
  unfold PT1 PM πAC
  have hz : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.1.1) := Poly.comp Poly.fst Poly.fst
  have hd : Poly (fun y : (α × ℕ) × ℕ × ℕ => dC a b (crs y.1.1)) := dC_c a b (Poly.comp hc hz)
  have hr : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.1.2) := Poly.comp Poly.snd Poly.fst
  have hρ : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.2.1) := Poly.comp Poly.fst Poly.snd
  have hj : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.2.2) := Poly.comp Poly.snd Poly.snd
  have hg := Poly.comp (gZ_c a b hb hc hp hh hi) hz
  have hR := rowsG_c hd hg
  have hnT : Poly (fun y : (α × ℕ) × ℕ × ℕ => nT (dC a b (crs y.1.1))
      (gOf ((lvC (dC a b (crs y.1.1)) (rrC (crs y.1.1) (pp y.1.1)) (h y.1.1)).getD (i y.1.1) dSM))) := by
    unfold nT; exact mul_c (mul_c (mul_c (mul_c (mul_c hd hd) hd) hd) hR) hd
  have hoff := add_c (Poly.comp (stepOffZ_c a b hb hc hp hh hi) hz)
    (mul_c (add_c (add_c hnT (mul_c (add_c (mul_c hr hR) hρ) hd)) hj) (wC_c a b (Poly.comp hc hz)))
  exact Poly.ite_prop (and_c (Poly.nat_lt_comp hr (mul_c hd hd)) (and_c (Poly.nat_lt_comp hρ hR)
    (Poly.nat_lt_comp hj hd))) (accE_c a b (Poly.comp hc hz) (Poly.comp hs hz) hoff) (const_c 0)

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_pv5 -/
section

/-! # Corollary 6.16, part 53: polynomial time, commitments and the validity check -/

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Parse

theorem dC_pos (a b : ℕ) (hb : 1 ≤ b) (crs : List Bool) : 0 < dC a b crs := by
  have := lam_le_d a b hb crs; unfold dC; omega

theorem nT_le (d g : ℕ) (hg : g ≤ d) : nT d g ≤ (d + 2) ^ 13 := by
  unfold nT rowsG lB mC L0
  have h1 : (d + 2) ^ 13 = (d + 2) ^ 3 * (d + 2) ^ 10 := by ring
  have h2 : 4 * (g + 1) ≤ (d + 2) ^ 3 := by
    have h4 : 4 ≤ (d + 2) * (d + 2) := by nlinarith
    calc 4 * (g + 1) ≤ 4 * (d + 2) := by omega
      _ ≤ (d + 2) * (d + 2) * (d + 2) := Nat.mul_le_mul_right _ h4
      _ = (d + 2) ^ 3 := by ring
  have h3 : d ^ 10 ≤ (d + 2) ^ 10 := Nat.pow_le_pow_left (by omega) _
  calc d * d * d * d * ((g + 1) * (2 * d * d * (2 * d * d * d))) * d = 4 * (g + 1) * d ^ 10 := by ring
    _ ≤ (d + 2) ^ 3 * (d + 2) ^ 10 := Nat.mul_le_mul h2 h3
    _ = _ := h1.symm

theorem nLc_le (d g : ℕ) (hg : g ≤ d) : nLc d g ≤ (d + 2) ^ 13 := by
  refine le_trans ?_ (nT_le d g hg)
  unfold nLc nT
  have : d * d * rowsG d g * d ≤ d * d * (d * d * rowsG d g * d) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact Nat.le_mul_of_pos_left _ (by positivity)
  calc d * d * rowsG d g * d ≤ d * d * (d * d * rowsG d g * d) := this
    _ = _ := by ring

theorem dd_le_wit (a b : ℕ) (crs : List Bool) : dC a b crs * dC a b crs ≤ (witE a b 8 crs).length := by
  refine le_trans ?_ (witE_len a b 8 crs)
  unfold dC
  set D := dS a b (crsLN crs).1 (crsLN crs).2
  calc D * D ≤ (D + 2) ^ 2 := by nlinarith
    _ ≤ (D + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)

section
variable {α : Type} [Coding α]

/-- `validB` is polynomial-time, given a witness of length `≥ (d+2)^13`. -/
theorem poly_validB {dd B g : α → ℕ} (hdd : Poly dd) (hB : Poly B) (hg : Poly g) {π : α → LPf}
    (hT : PT3 (fun z => (π z).T)) (hL : PT1 (fun z => (π z).L)) {Wt : α → List Unit} (hW : Poly Wt)
    (hgd : ∀ z, g z ≤ dd z) (hWb : ∀ z, (dd z + 2) ^ 13 ≤ (Wt z).length) [Inhabited α] :
    Poly (fun z => validB (dd z) (B z) (g z) (π z)) := by
  unfold validB
  have hd : Poly (fun y : α × ℕ => dd y.1) := Poly.comp hdd Poly.fst
  have hR : Poly (fun y : α × ℕ => rowsG (dd y.1) (g y.1)) := rowsG_c hd (Poly.comp hg Poly.fst)
  have hk : Poly (fun y : α × ℕ => y.2) := Poly.snd
  refine Poly.comp Poly.bool_and (Poly.pair ?_ ?_)
  · refine all_range_c (p := fun y : α × ℕ => decide (((π y.1).T (y.2 / dd y.1 / rowsG (dd y.1) (g y.1) / dd y.1 / dd y.1)
        (y.2 / dd y.1 / rowsG (dd y.1) (g y.1) / dd y.1 % dd y.1) (y.2 / dd y.1 / rowsG (dd y.1) (g y.1) % dd y.1)
        (y.2 / dd y.1 % rowsG (dd y.1) (g y.1)) (y.2 % dd y.1)).natAbs ≤ B y.1)) ?_ ?_ hW ?_
    · have hq := div_c (div_c hk hd) hR
      have hv : Poly (fun y : α × ℕ => (π y.1).T (y.2 / dd y.1 / rowsG (dd y.1) (g y.1) / dd y.1 / dd y.1)
          (y.2 / dd y.1 / rowsG (dd y.1) (g y.1) / dd y.1 % dd y.1) (y.2 / dd y.1 / rowsG (dd y.1) (g y.1) % dd y.1)
          (y.2 / dd y.1 % rowsG (dd y.1) (g y.1)) (y.2 % dd y.1)) :=
        Poly.comp hT (Poly.pair (Poly.pair Poly.fst (Poly.pair (div_c (div_c hq hd) hd) (Poly.pair (mod_c (div_c hq hd) hd)
          (mod_c hq hd)))) (Poly.pair (mod_c (div_c hk hd) hR) (mod_c hk hd)))
      exact Poly.nat_le_comp (inatAbs_c hv) (Poly.comp hB Poly.fst)
    · unfold nT; exact mul_c (mul_c (mul_c (mul_c (mul_c hdd hdd) hdd) hdd) (rowsG_c hdd hg)) hdd
    · intro z; exact (nT_le _ _ (hgd z)).trans (hWb z)
  · refine all_range_c (p := fun y : α × ℕ => decide (((π y.1).L (y.2 / dd y.1 / rowsG (dd y.1) (g y.1))
        (y.2 / dd y.1 % rowsG (dd y.1) (g y.1)) (y.2 % dd y.1)).natAbs ≤ B y.1)) ?_ ?_ hW ?_
    · have hv : Poly (fun y : α × ℕ => (π y.1).L (y.2 / dd y.1 / rowsG (dd y.1) (g y.1))
          (y.2 / dd y.1 % rowsG (dd y.1) (g y.1)) (y.2 % dd y.1)) :=
        Poly.comp hL (Poly.pair (Poly.pair Poly.fst (div_c (div_c hk hd) hR)) (Poly.pair (mod_c (div_c hk hd) hR) (mod_c hk hd)))
      exact Poly.nat_le_comp (inatAbs_c hv) (Poly.comp hB Poly.fst)
    · unfold nLc; exact mul_c (mul_c (mul_c hdd hdd) (rowsG_c hdd hg)) hdd
    · intro z; exact (nLc_le _ _ (hgd z)).trans (hWb z)

/-- `eqMatB` is polynomial-time. -/
theorem poly_eqMatB [Inhabited α] {dd : α → ℕ} (hdd : Poly dd) {A B : α → Mat} (hA : PM A) (hB : PM B)
    {Wt : α → List Unit} (hW : Poly Wt) (hWb : ∀ z, dd z * dd z ≤ (Wt z).length) :
    Poly (fun z => eqMatB (dd z) (A z) (B z)) := by
  unfold eqMatB
  have hd : Poly (fun y : α × ℕ => dd y.1) := Poly.comp hdd Poly.fst
  refine all_range_c (p := fun y : α × ℕ => decide (A y.1 (y.2 / dd y.1) (y.2 % dd y.1) = B y.1 (y.2 / dd y.1) (y.2 % dd y.1)))
    (ieq_c (pm_app hA Poly.fst (div_c Poly.snd hd) (mod_c Poly.snd hd)) (pm_app hB Poly.fst (div_c Poly.snd hd) (mod_c Poly.snd hd)))
    (mul_c hdd hdd) hW hWb

end

section
variable (a b : ℕ) (hb : 1 ≤ b) {α : Type} [Coding α] [Inhabited α] {crs pp st : α → List Bool} (hc : Poly crs)
  (hp : Poly pp) (hs : Poly st) {t h : α → ℕ} (ht : Poly t) (hh : Poly h)
  (hhp : ∀ z, h z ≤ (rrC (crs z) (pp z)).1)
include hb hc hp ht hh hhp

/-- **The input commitment from the tables** is polynomial-time. -/
theorem pm_icomZ : PM (fun z => icomT (rrC (crs z) (pp z)).1
    (CuB (dC a b (crs z)) (wC a b (crs z)) (DC a b (crs z) (pp z)) 0 (ppB (pp z)))
    (CuB (dC a b (crs z)) (wC a b (crs z)) (DC a b (crs z) (pp z)) 1 (ppB (pp z))) (t z / 2 ^ h z - 1) (h z)) := by
  unfold icomT
  have hpz := pZ_c hc hp
  have hK : Poly (fun z => t z / 2 ^ h z - 1) :=
    sub_c (div_c ht (powW_c (const_c 2) hh (wit3_c hc) (fun z => by
      have := hhp z; have := rrC_p (crs z) (pp z); have := wit3_len (crs z); omega))) (const_c 1)
  refine pm_add (pm_CuB a b hc hp 0 hh (const_c 0)) ?_
  refine pm_sum (F := fun z c => if 1 ≤ c ∧ c + h z ≤ (rrC (crs z) (pp z)).1 then
      (if (t z / 2 ^ h z - 1) / 2 ^ ((rrC (crs z) (pp z)).1 - c - h z) % 2 = 1 then
        CuB (dC a b (crs z)) (wC a b (crs z)) (DC a b (crs z) (pp z)) 0 (ppB (pp z)) (h z) c else 0)
      else if 1 ≤ c ∧ (rrC (crs z) (pp z)).1 < c + h z then
        CuB (dC a b (crs z)) (wC a b (crs z)) (DC a b (crs z) (pp z)) 1 (ppB (pp z)) (h z) c else 0)
    ?_ (add_c hpz (const_c 1)) (wit3_c hc) (fun z => by
      have := rrC_p (crs z) (pp z); have := wit3_len (crs z); omega)
  have hz : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.1.1) := Poly.comp Poly.fst Poly.fst
  have hcc : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.1.2) := Poly.comp Poly.snd Poly.fst
  have hp1 : Poly (fun y : (α × ℕ) × ℕ × ℕ => (rrC (crs y.1.1) (pp y.1.1)).1) :=
    Poly.comp (g := fun y : (α × ℕ) × ℕ × ℕ => y.1.1) hpz hz
  have hh1 : Poly (fun y : (α × ℕ) × ℕ × ℕ => h y.1.1) := Poly.comp (g := fun y : (α × ℕ) × ℕ × ℕ => y.1.1) hh hz
  have hU := pm_CuB a b (Poly.comp hc Poly.fst) (Poly.comp hp Poly.fst) 0 (Poly.comp hh Poly.fst) (Poly.snd (α := α) (β := ℕ))
  have hP := pm_CuB a b (Poly.comp hc Poly.fst) (Poly.comp hp Poly.fst) 1 (Poly.comp hh Poly.fst) (Poly.snd (α := α) (β := ℕ))
  unfold PM at hU hP
  have hU' : Poly (fun y : (α × ℕ) × ℕ × ℕ => CuB (dC a b (crs y.1.1)) (wC a b (crs y.1.1)) (DC a b (crs y.1.1) (pp y.1.1)) 0
      (ppB (pp y.1.1)) (h y.1.1) y.1.2 y.2.1 y.2.2) := hU
  have hP' : Poly (fun y : (α × ℕ) × ℕ × ℕ => CuB (dC a b (crs y.1.1)) (wC a b (crs y.1.1)) (DC a b (crs y.1.1) (pp y.1.1)) 1
      (ppB (pp y.1.1)) (h y.1.1) y.1.2 y.2.1 y.2.2) := hP
  have hK1 : Poly (fun y : (α × ℕ) × ℕ × ℕ => t y.1.1 / 2 ^ h y.1.1 - 1) :=
    Poly.comp (g := fun y : (α × ℕ) × ℕ × ℕ => y.1.1) hK hz
  have e : ∀ (P1 P2 P3 : Prop) [Decidable P1] [Decidable P2] [Decidable P3] (A B : Mat) (i j : ℕ),
      (if P1 then (if P2 then A else 0) else if P3 then B else 0) i j =
        if P1 then (if P2 then A i j else 0) else if P3 then B i j else 0 := by
    intro P1 P2 P3 _ _ _ A B i j; split_ifs <;> rfl
  simp only [e]
  refine Poly.ite_prop (and_c (Poly.nat_le_comp (const_c 1) hcc) (Poly.nat_le_comp (add_c hcc hh1) hp1))
    (Poly.ite_prop (divbit_c hK1 (sub_c (sub_c hp1 hcc) hh1)) hU' (const_c 0))
    (Poly.ite_prop (and_c (Poly.nat_le_comp (const_c 1) hcc) (Poly.nat_lt_comp hp1 (add_c hcc hh1))) hP' (const_c 0))

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_pv6 -/
section

/-! # Corollary 6.16, part 54: the verifier is polynomial-time -/

namespace PPADSIS.SubexpSIS.U6

open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

section
variable (a b : ℕ) (crs pp st : List Bool) (t h : ℕ)
def C0Z : Mat := icomT (rrC crs pp).1 (CuB (dC a b crs) (wC a b crs) (DC a b crs pp) 0 (ppB pp))
  (CuB (dC a b crs) (wC a b crs) (DC a b crs pp) 1 (ppB pp)) (t / 2 ^ h - 1) h
def ssZ : List (Step × ℕ) := lvC (dC a b crs) (rrC crs pp) h
def πZ : ℕ → LPf := πAC (dC a b crs) (wC a b crs) (rrC crs pp) st h
def QZ : ℕ → ℕ → ℕ → ℕ → Mat := DqB (dC a b crs) (wC a b crs) (DC a b crs pp) (ppB pp) h
def CoutZ : Mat := bcom (dC a b crs) (crsW a b crs)
  (ew ((st.drop (offsC (dC a b crs) (wC a b crs) (rrC crs pp) h + 1)).take (widthR (rrC crs pp) h)))
end

end PPADSIS.SubexpSIS.U6

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Parse

theorem band_c {α : Type} [Coding α] {f g : α → Bool} (hf : Poly f) (hg : Poly g) : Poly (fun z => f z && g z) :=
  Poly.comp Poly.bool_and (Poly.pair hf hg)

theorem allnot_c {α : Type} [Coding α] [Inhabited α] {l : α → List Bool} (hl : Poly l) : Poly (fun z => (l z).all (fun b => !b)) := by
  have e : (fun z => (l z).all (fun b => !b)) = fun z => ((l z).filter (fun b => b)).isEmpty := by
    funext z; rw [Bool.eq_iff_iff, List.all_eq_true, List.isEmpty_iff, List.filter_eq_nil_iff]; simp
  rw [e]
  exact Poly.comp Poly.list_empty (Poly.list_filter (f := fun (_ : α) (b : Bool) => b) Poly.snd hl)

theorem slotFmt_c {α : Type} [Coding α] [Inhabited α] {l : α → List Bool} (hl : Poly l) : Poly (fun z => slotFmt (l z)) := by
  unfold slotFmt
  have e : (fun z => (l z).headD false) = fun z => (l z).head?.getD false := by
    funext z; rw [List.headD_eq_head?_getD]
  have hh : Poly (fun z => (l z).headD false) := by rw [e]; exact Poly.list_head_comp false hl
  exact Poly.comp Poly.bool_or (Poly.pair hh (allnot_c hl))

section
variable (a b : ℕ) (hb : 1 ≤ b) {α : Type} [Coding α] [Inhabited α] {crs pp st : α → List Bool} (hc : Poly crs)
  (hp : Poly pp) (hs : Poly st) {t h : α → ℕ} (ht : Poly t) (hh : Poly h)
  (hhp : ∀ z, h z ≤ (rrC (crs z) (pp z)).1)
include hb hc hp hs ht hh hhp

theorem gZ_le {i : α → ℕ} (z : α) :
    gOf ((ssZ a b (crs z) (pp z) (h z)).getD (i z) dSM) ≤ dC a b (crs z) := by
  have h1 := lvC_g (dC a b (crs z)) (rrC (crs z) (pp z)) (h z) (i z)
  have h2 := rrC_p (crs z) (pp z)
  have h3 := lam_le_d a b hb (crs z)
  have h4 := hhp z
  unfold ssZ; unfold dC at h3 ⊢; unfold dC at h1
  have := min_le_left (h z) (rrC (crs z) (pp z)).1
  omega

theorem pm_cinZ {i : α → ℕ} (hi : Poly i) :
    PM (fun z => cinF (dC a b (crs z)) (crsW a b (crs z)) (crsV a b (crs z)) (C0Z a b (crs z) (pp z) (t z) (h z))
      (ssZ a b (crs z) (pp z) (h z)) (πZ a b (crs z) (pp z) (st z) (h z)) (i z)) := by
  have hS : SzOK (fun z => dC a b (crs z)) (fun z => witE a b 8 (crs z)) :=
    ⟨dC_c a b hc, witE_c a b 8 hc, fun z => witE_len a b 8 (crs z)⟩
  have hW := pm_crsW a b hc
  have hV := pm_crsV a b hc
  have hi1 : Poly (fun z => i z - 1) := sub_c hi (const_c 1)
  have hD := poly_derY hS hW hV (pt_πL a b hb hc hp hs hh hi1) (gZ_c a b hb hc hp hh hi1)
    (fun z => gZ_le a b hb hc hp hs ht hh hhp (i := fun z => i z - 1) z) (fun z => dC_pos a b hb (crs z)) (fun z => crsM_sup 0 (crs z))
  have hU := pm_unvec (dC_c a b hc) hD
  have h0 := pm_icomZ a b hb hc hp ht hh hhp
  unfold cinF PM
  simp only [ite_apply]
  exact Poly.ite_prop (Poly.nat_eq_comp (Poly.comp hi pm_z) (const_c 0)) h0 hU

theorem pm_CoutZ : PM (fun z => CoutZ a b (crs z) (pp z) (st z) (h z)) := by
  unfold CoutZ
  exact pm_bcom (dC_c a b hc) (witE_c a b 8 hc) (fun z => witE_len a b 8 (crs z)) (pm_crsW a b hc)
    (pv_ew (take_c (drop_c hs (add_c (offsZ_c a b hb hc hp hh) (const_c 1))) (poly_widthR (rrC_c hc hp) hh)))

/-- **The chain check** is polynomial-time. -/
theorem poly_chainZ : Poly (fun z => chainBf (dC a b (crs z)) (crsW a b (crs z)) (crsV a b (crs z)) (BC a b (crs z))
    (C0Z a b (crs z) (pp z) (t z) (h z)) (QZ a b (crs z) (pp z) (h z)) (ssZ a b (crs z) (pp z) (h z))
    (πZ a b (crs z) (pp z) (st z) (h z)) (CoutZ a b (crs z) (pp z) (st z) (h z))) := by
  unfold chainBf
  have hss : Poly (fun z => ssZ a b (crs z) (pp z) (h z)) := lvZ_c a b hb hc hp hh
  refine Poly.comp Poly.bool_and (Poly.pair ?_ ?_)
  · -- the steps, in the context `(z, i)`
    have hc' : Poly (fun x : α × ℕ => crs x.1) := Poly.comp hc Poly.fst
    have hp' : Poly (fun x : α × ℕ => pp x.1) := Poly.comp hp Poly.fst
    have hs' : Poly (fun x : α × ℕ => st x.1) := Poly.comp hs Poly.fst
    have ht' : Poly (fun x : α × ℕ => t x.1) := Poly.comp ht Poly.fst
    have hh' : Poly (fun x : α × ℕ => h x.1) := Poly.comp hh Poly.fst
    have hhp' : ∀ x : α × ℕ, h x.1 ≤ (rrC (crs x.1) (pp x.1)).1 := fun x => hhp x.1
    have hS : SzOK (fun x : α × ℕ => dC a b (crs x.1)) (fun x => witE a b 8 (crs x.1)) :=
      ⟨dC_c a b hc', witE_c a b 8 hc', fun x => witE_len a b 8 (crs x.1)⟩
    have hg := gZ_c a b hb hc' hp' hh' (Poly.snd (α := α) (β := ℕ))
    have hgd : ∀ x : α × ℕ, gOf ((ssZ a b (crs x.1) (pp x.1) (h x.1)).getD x.2 dSM) ≤ dC a b (crs x.1) :=
      fun x => gZ_le a b hb hc' hp' hs' ht' hh' hhp' (i := Prod.snd) x
    have hval := poly_validB (dC_c a b hc') (BC_c a b hc') hg (pt_πT a b hb hc' hp' hs' hh' Poly.snd)
      (pt_πL a b hb hc' hp' hs' hh' Poly.snd) (witE_c a b 13 hc') hgd (fun x => witE_len a b 13 (crs x.1))
    have hacc := poly_accB hS (pm_crsW a b hc') (pm_crsV a b hc') hg hgd (fun x => dC_pos a b hb (crs x.1))
      (fun x => crsM_sup 0 (crs x.1)) (pm_cinZ a b hb hc' hp' hs' ht' hh' hhp' Poly.snd)
      (pt_DqB a b hc' hp' hh' Poly.snd) (pt_πT a b hb hc' hp' hs' hh' Poly.snd) (pt_πL a b hb hc' hp' hs' hh' Poly.snd)
    exact all_range_c (Poly.comp Poly.bool_and (Poly.pair hval hacc)) (len_c hss) (unitmap_c hss) (fun z => by simp)
  · exact poly_eqMatB (dC_c a b hc) (pm_cinZ a b hb hc hp hs ht hh hhp (len_c hss)) (pm_CoutZ a b hb hc hp hs ht hh hhp)
      (witE_c a b 8 hc) (fun z => dd_le_wit a b (crs z))

/-- **The body for one height** is polynomial-time. -/
theorem poly_bodyZ : Poly (fun z => bodyC (dC a b (crs z)) (wC a b (crs z)) (rrC (crs z) (pp z)) (crsW a b (crs z))
    (crsV a b (crs z)) (BC a b (crs z)) (t z) (st z) (QZ a b (crs z) (pp z))
    (CuB (dC a b (crs z)) (wC a b (crs z)) (DC a b (crs z) (pp z)) 0 (ppB (pp z)))
    (CuB (dC a b (crs z)) (wC a b (crs z)) (DC a b (crs z) (pp z)) 1 (ppB (pp z))) (h z)) := by
  unfold bodyC
  have hbit := bit_c ht hh
  exact Poly.ite_prop (eqtrue_c (lgetD_c false hs (offsZ_c a b hb hc hp hh)))
    (Poly.comp Poly.bool_and (Poly.pair hbit (poly_chainZ a b hb hc hp hs ht hh hhp)))
    (Poly.comp Poly.bool_not hbit)

end

section
variable (a b : ℕ) (hb : 1 ≤ b) {α : Type} [Coding α] [Inhabited α] {crs pp st : α → List Bool} (hc : Poly crs)
  (hp : Poly pp) (hs : Poly st) {t : α → ℕ} (ht : Poly t)
include hb hc hp hs ht

set_option maxHeartbeats 2000000 in
/-- **The clamped verifier** is polynomial-time. -/
theorem poly_verZ : Poly (fun z => verC (dC a b (crs z)) (wC a b (crs z)) (rrC (crs z) (pp z)) (crsW a b (crs z))
    (crsV a b (crs z)) (BC a b (crs z)) (ℓC a b (crs z)) (t z) (st z) (QZ a b (crs z) (pp z))
    (CuB (dC a b (crs z)) (wC a b (crs z)) (DC a b (crs z) (pp z)) 0 (ppB (pp z)))
    (CuB (dC a b (crs z)) (wC a b (crs z)) (DC a b (crs z) (pp z)) 1 (ppB (pp z)))) := by
  unfold verC fmtOKC
  have hpz := pZ_c hc hp
  have hℓ := ℓC_c a b hc
  have hoffP : Poly (fun z => offsC (dC a b (crs z)) (wC a b (crs z)) (rrC (crs z) (pp z)) ((rrC (crs z) (pp z)).1 + 1)) :=
    offsZ_c a b hb hc hp (add_c hpz (const_c 1))
  have hwit : ∀ z, (rrC (crs z) (pp z)).1 + 1 ≤ (wit3 (crs z)).length := fun z => by
    have := rrC_p (crs z) (pp z); have := wit3_len (crs z); omega
  -- the slot formats
  have hc' : Poly (fun x : α × ℕ => crs x.1) := Poly.comp hc Poly.fst
  have hp' : Poly (fun x : α × ℕ => pp x.1) := Poly.comp hp Poly.fst
  have hs' : Poly (fun x : α × ℕ => st x.1) := Poly.comp hs Poly.fst
  have ht' : Poly (fun x : α × ℕ => t x.1) := Poly.comp ht Poly.fst
  have hm : Poly (fun x : α × ℕ => min x.2 (rrC (crs x.1) (pp x.1)).1) :=
    min_c Poly.snd (Poly.comp (g := (Prod.fst : α × ℕ → α)) hpz Poly.fst)
  have hmp : ∀ x : α × ℕ, min x.2 (rrC (crs x.1) (pp x.1)).1 ≤ (rrC (crs x.1) (pp x.1)).1 := fun x => min_le_right _ _
  have hslot : Poly (fun x : α × ℕ => slotFmt ((st x.1).drop (offsC (dC a b (crs x.1)) (wC a b (crs x.1))
      (rrC (crs x.1) (pp x.1)) (min x.2 (rrC (crs x.1) (pp x.1)).1)) |>.take (slotLenC (dC a b (crs x.1))
      (wC a b (crs x.1)) (rrC (crs x.1) (pp x.1)) (min x.2 (rrC (crs x.1) (pp x.1)).1)))) := by
    refine slotFmt_c (take_c (drop_c hs' (offsZ_c a b hb hc' hp' hm)) ?_)
    exact Poly.comp (slotLenC_c a b hb hc hp) (Poly.pair Poly.fst hm)
  have hfmt := all_range_c hslot (add_c hpz (const_c 1)) (wit3_c hc) hwit
  have hbody := all_range_c (poly_bodyZ a b hb hc' hp' hs' ht' hm hmp) (add_c hpz (const_c 1)) (wit3_c hc) hwit
  have hpow : Poly (fun z => 2 ^ (rrC (crs z) (pp z)).1) := powW_c (const_c 2) hpz (wit3_c hc) (fun z => by
    have := hwit z; omega)
  have T1 : Poly (fun z => decide ((st z).length = ℓC a b (crs z))) := Poly.nat_eq_comp (len_c hs) hℓ
  have T2 : Poly (fun z => decide (offsC (dC a b (crs z)) (wC a b (crs z)) (rrC (crs z) (pp z))
      ((rrC (crs z) (pp z)).1 + 1) ≤ ℓC a b (crs z))) := Poly.nat_le_comp hoffP hℓ
  have T4 := allnot_c (drop_c hs hoffP)
  have T5 : Poly (fun z => decide (valBE ((st z).take ((rrC (crs z) (pp z)).1 + 1)) = t z)) :=
    Poly.nat_eq_comp (valBE_c (take_c hs (add_c hpz (const_c 1)))) ht
  have T6 : Poly (fun z => decide (t z ≤ 2 ^ (rrC (crs z) (pp z)).1)) := Poly.nat_le_comp ht hpow
  exact band_c (band_c (band_c (band_c (band_c (band_c T1 T2) hfmt) T4) T5) T6) hbody

end

end PPADSIS.SubexpSIS.U6P

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Parse

theorem vZ_eq (a b : ℕ) (z : List Bool × List Bool × ℕ × List Bool) :
    vZ a b z = if (parseR (pBits z.2.1)).1 ≤ (crsLN z.1).1 + 1 then
      verC (dC a b z.1) (U6.wC a b z.1) (rrC z.1 z.2.1) (crsW a b z.1) (crsV a b z.1) (BC a b z.1) (ℓC a b z.1) z.2.2.1 z.2.2.2
        (QZ a b z.1 z.2.1) (CuB (dC a b z.1) (U6.wC a b z.1) (DC a b z.1 z.2.1) 0 (ppB z.2.1))
        (CuB (dC a b z.1) (U6.wC a b z.1) (DC a b z.1 z.2.1) 1 (ppB z.2.1)) else false := by
  unfold vZ
  split_ifs with hg
  · have hr : rrC z.1 z.2.1 = parseR (pBits z.2.1) := by unfold rrC; rw [if_pos hg]
    rw [← verC_eq]
    unfold QZ DC ppB dC U6.wC BC ℓC
    rw [hr]
  · rfl

/-- **The word-level verifier is polynomial-time.** -/
theorem vZ_poly (a b : ℕ) (hb : 1 ≤ b) : Poly (vZ a b) := by
  have hc : Poly (fun z : List Bool × List Bool × ℕ × List Bool => z.1) := Poly.fst
  have hp : Poly (fun z : List Bool × List Bool × ℕ × List Bool => z.2.1) := Poly.comp Poly.fst Poly.snd
  have ht : Poly (fun z : List Bool × List Bool × ℕ × List Bool => z.2.2.1) := Poly.comp Poly.fst (Poly.comp Poly.snd Poly.snd)
  have hs : Poly (fun z : List Bool × List Bool × ℕ × List Bool => z.2.2.2) := Poly.comp Poly.snd (Poly.comp Poly.snd Poly.snd)
  have e : vZ a b = fun z => vZ a b z := rfl
  rw [e]
  simp only [vZ_eq]
  exact Poly.ite_prop (Poly.nat_le_comp (Poly.comp Poly.fst (Poly.comp parseR_poly (pBits_c hp))) (add_c (lam_c hc) (const_c 1)))
    (poly_verZ a b hb hc hp hs ht) (const_c false)

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_mcong -/
section

/-! # Corollary 6.16, part 55: `Merge` reads the digest and the commitments only on the box -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6P

section
variable {d : ℕ}

theorem zb_congr (hd : 0 < d) {C0 C0' C1 C1' : Mat} (h0 : Box2 d C0 C0') (h1 : Box2 d C1 C1') (i : ℕ) (hi : i < lB d)
    (k : ℕ) : zb d (vecM d (hst d C0 C1)) i k = zb d (vecM d (hst d C0' C1')) i k := by
  have hm := mC_pos hd
  have hx : i / mC d < L0 d := by rw [Nat.div_lt_iff_lt_mul hm]; exact hi
  have hx2 : i / mC d / d < 2 * d := by rw [Nat.div_lt_iff_lt_mul hd]; unfold L0 at hx; nlinarith
  simp only [zb, vecM, hst]
  split_ifs with h1' h2'
  · exact h0 _ (Nat.mod_lt _ hd) _ h2'
  · exact h1 _ (Nat.mod_lt _ hd) _ (by omega)
  · rfl

/-- **`Merge` reads `Q`, `C0`, `C1` only on the box.** -/
theorem nmergeStep_congr (hd : 0 < d) (W V : Mat) (g : ℕ) {Q Q' : ℕ → ℕ → ℕ → Mat} {C0 C0' C1 C1' : Mat}
    (hQ : Box3 d Q Q') (h0 : Box2 d C0 C0') (h1 : Box2 d C1 C1') (π0 π1 : LPf) :
    nmergeStep d W V g Q C0 C1 π0 π1 = nmergeStep d W V g Q' C0' C1' π0 π1 := by
  have hA : ∀ b i, i < lB d → ∀ l, mm (mC d) (zb d (vecM d (hst d C0 C1))) (Jb d b) i l =
      mm (mC d) (zb d (vecM d (hst d C0' C1'))) (Jb d b) i l := by
    intro b i hi l; simp only [mm]; exact sum_congr rfl (fun k _ => by rw [zb_congr hd h0 h1 i hi k])
  have hev : ∀ r' < d * d, ∀ (M : Mat) (l j : ℕ), l < d → j < d → ev d (Q r') M l j = ev d (Q' r') M l j := by
    intro r' hr' M l j hl hj
    simp only [ev, Finset.sum_apply, sm]
    refine sum_congr rfl (fun μ' hμ' => sum_congr rfl (fun ν' hν' => ?_))
    rw [hQ r' hr' μ' (mem_range.1 hμ') ν' (mem_range.1 hν') l hl j hj]
  unfold nmergeStep canonP
  simp only [LPf.mk.injEq]
  constructor
  · funext r μ ν i j
    split_ifs with hb
    · obtain ⟨hr, hμ, hν, hi, hj⟩ := hb
      simp only [mergeT, Finset.sum_apply, sm]
      refine sum_congr rfl (fun b _ => sum_congr rfl (fun r' hr' => ?_))
      congr 1
      by_cases hil : i < lB d
      · simp only [vst, if_pos hil, mm]
        refine sum_congr rfl (fun l hl => ?_)
        have := hA b i hil l; simp only [mm] at this
        rw [this, hev r' (mem_range.1 hr') _ l j (mem_range.1 hl) hj]
      · simp only [vst, if_neg hil]
    · rfl
  · funext r i j
    split_ifs with hb
    · simp only [mergeL, Finset.sum_apply, sm]
      refine sum_congr rfl (fun b _ => sum_congr rfl (fun r' _ => ?_))
      congr 1
      by_cases hil : i < lB d
      · simp only [vst, if_pos hil, mm]
        refine sum_congr rfl (fun l _ => ?_)
        have := hA b i hil l; simp only [mm] at this
        rw [this]
      · simp only [vst, if_neg hil]
    · rfl

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_upw -/
section

/-! # Corollary 6.16, part 56: the word-level `Update` (definitions) -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

/-- The circuit data `Update` uses. -/
structure CU where
  D : CD
  leafE : List Bool → List Bool
  combE : ℕ → List Bool → List Bool
  fresh : ℕ → List Step

def cuOf (d : ℕ) (C : RTC) : CU := ⟨cdOf d C, C.leaf.eval, fun h => (C.combAt (h + 1)).eval, fun h => lev d C (h + 1)⟩
def cuR (d : ℕ) (rr : RR) : CU :=
  ⟨cdR d rr, evalR rr.2.1, fun h => evalR (rr.2.2.getD h (0, [], [])), fun h => levR (L0 d) rr (h + 1)⟩

def b01 (b : Bool) : ℤ := if b then 1 else 0

section
variable (d : ℕ) (W V : Mat) (B : ℕ)

/-- `Merge` along a chain, with indexed digests. -/
def mergedListQ : List (Step × ℕ) → (ℕ → ℕ → ℕ → ℕ → Mat) → List Mat → List Mat → List LPf → List LPf → List LPf
  | (s, m) :: ss, Qs, c0 :: cs0, c1 :: cs1, π0 :: πs0, π1 :: πs1 =>
    clampLP d B (s.1 + m + 1) (nmergeStep d W V (s.1 + m) (Qs 0) c0 c1 π0 π1) ::
      mergedListQ ss (fun i => Qs (i + 1)) cs0 cs1 πs0 πs1
  | _, _, _, _, _, _ => []

end

section
variable (d w : ℕ) (X : CU) (W V : Mat) (B ℓ : ℕ) (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat) (U P : ℕ → ℕ → Mat)

/-- `NMerge` from the tables. -/
def mergeNPT (h K : ℕ) (L R : NP) : NP :=
  ⟨X.combE h (L.y ++ R.y),
   mergedListQ d W V B (X.D.lv h) (Dq h)
      (chainC d W V (icomT X.D.p U P (2 * K) h) (X.D.lv h) L.πs)
      (chainC d W V (icomT X.D.p U P (2 * K + 1) h) (X.D.lv h) R.πs) L.πs R.πs ++
    hcanC d W V B ((X.fresh h).map (fun s => (s, 0))) (cat2 (L0 d) (ew L.y) (ew R.y))⟩

def leafNPT (t : ℕ) : NP := ⟨X.leafE (bitsBE X.D.p t), hcanC d W V B (X.D.lv 0) (inp d X.D.p t 0)⟩

/-- A carry at height `h`, packed into `ℓ` integers. -/
def packNP (h : ℕ) (Pn : NP) : List ℤ := ((Pn.y.map b01 ++ nodeEnts d (X.D.lv h) Pn.πs) ++ List.replicate ℓ 0).take ℓ

def unpNP (h : ℕ) (acc : List ℤ) : NP :=
  ⟨(acc.take (X.D.wid h)).map (fun v => decide (v = 1)), nodeOf d (X.D.lv h) (acc.drop (X.D.wid h))⟩

/-- The node proof stored in slot `h` of a state. -/
def slotNP (st : List Bool) (h : ℕ) : NP :=
  ⟨(st.drop (offsG d w X.D h + 1)).take (X.D.wid h), (List.range (X.D.lv h).length).map (πAG d w X.D st h)⟩

def actv (st : List Bool) (h : ℕ) : Bool := (List.range (h + 1)).all (fun h' => st.getD (offsG d w X.D h') false)

def carryOp (st : List Bool) (t : ℕ) (acc : List ℤ) (h : ℕ) : List ℤ :=
  if actv d w X st h then
    clampL ℓ B (packNP d X ℓ (h + 1) (mergeNPT d X W V B Dq U P h ((t + 1) / 2 ^ (h + 1) - 1) (slotNP d w X st h)
      (unpNP d X h acc)))
  else acc

def carry (st : List Bool) (t : ℕ) : List ℤ :=
  (List.range (X.D.p + 1)).foldl (carryOp d w X W V B ℓ Dq U P st t) (clampL ℓ B (packNP d X ℓ 0 (leafNPT d X W V B t)))

def hstar (st : List Bool) : ℕ := (List.range (X.D.p + 1)).findIdx (fun h => !st.getD (offsG d w X.D h) false)

def slotOut (st : List Bool) (t h : ℕ) : List Bool :=
  if h < hstar d w X st then List.replicate (slotLenG d w X.D h) false
  else if h = hstar d w X st then
    true :: (((carry d w X W V B ℓ Dq U P st t).take (X.D.wid h)).map (fun v => decide (v = 1)) ++
      entsBits w (((carry d w X W V B ℓ Dq U P st t).drop (X.D.wid h)).take (nodeSz d (X.D.lv h))))
  else (st.drop (offsG d w X.D h)).take (slotLenG d w X.D h)

/-- **The word-level `Update`.** -/
def updW (st : List Bool) : List Bool :=
  if decide (st.length = ℓ) && decide (offsG d w X.D (X.D.p + 1) ≤ ℓ) && decide (decTG X.D st < 2 ^ X.D.p) then
    ((bitsBE (X.D.p + 1) (decTG X.D st + 1) ++
      (List.range (X.D.p + 1)).flatMap (slotOut d w X W V B ℓ Dq U P st (decTG X.D st))) ++ List.replicate ℓ false).take ℓ
  else st

end

theorem updW_len (d w : ℕ) (X : CU) (W V : Mat) (B ℓ : ℕ) (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat) (U P : ℕ → ℕ → Mat)
    (st : List Bool) (hst : st.length = ℓ) : (updW d w X W V B ℓ Dq U P st).length = ℓ := by
  unfold updW
  split_ifs
  · rw [List.length_take, min_eq_left (by simp; omega)]
  · exact hst

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_uph1 -/
section

/-! # Corollary 6.16, part 57: the word-level `Update` on honest data (1) -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

section
variable {d : ℕ}

theorem ents_bound (B : ℕ) : ∀ (ss : List (Step × ℕ)) (πs : List LPf),
    List.Forall₂ (fun sm π => ValidP d B (sm.1.1 + sm.2) π) ss πs → ∀ v ∈ nodeEnts d ss πs, |v| ≤ B := by
  intro ss πs hf
  induction hf with
  | nil => intro v hv; simp [nodeEnts] at hv
  | cons hπ _ ih =>
    intro v hv
    simp only [nodeEnts, List.zipWith_cons_cons, List.flatten_cons, List.mem_append] at hv ih
    rcases hv with hv | hv
    · simp only [stepEnts, List.mem_append, List.mem_map, List.mem_range] at hv
      rcases hv with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
      · exact hπ.2.2.1 _ _ _ _ _
      · exact hπ.2.2.2 _ _ _
    · exact ih v hv

/-- The honest node at `(h, K)`: sizes, canonical form, and entry bound. -/
theorem hnode_good (hd : 0 < d) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V) (hW : Bin W) (hV : Bin V)
    (B : ℕ) (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B)
    (h K : ℕ) (hh : h ≤ C.p) :
    (hnode d W V C h K).y.length = C.width h ∧ Canon d (levsM d C h) (hnode d W V C h K).πs ∧
      ∀ v ∈ nodeEnts d (levsM d C h) (hnode d W V C h K).πs, |v| ≤ B := by
  obtain ⟨-, hc⟩ := node_complete' hd W V hWs hVs hW hV B C h K hC hL hh
    (hB.trans' (Nat.pow_le_pow_right (Nat.one_le_pow _ _ ((Sz_facts hd _).2.2.2.2.2)) (by omega)))
  exact ⟨nodeVal_len C h _, hcan_canon W V _ _, ents_bound B _ _ (hcan_valid W V B _ _ _ _ hc)⟩

theorem nodeOf_append : ∀ (ss : List (Step × ℕ)) (E r : List ℤ), nodeSz d ss ≤ E.length →
    nodeOf d ss (E ++ r) = nodeOf d ss E
  | [], _, _, _ => rfl
  | sm :: ss, E, r, h => by
    simp only [nodeSz, List.map_cons, List.sum_cons] at h
    simp only [nodeOf]
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      nodeOf_append ss _ r (by simp only [nodeSz, List.length_drop]; omega)]

theorem b01_dec (b : Bool) : decide (b01 b = 1) = b := by cases b <;> simp [b01]

theorem packNP_len (X : CU) (ℓ h : ℕ) (Pn : NP) : (packNP d X ℓ h Pn).length = ℓ := by
  unfold packNP; rw [List.length_take, min_eq_left (by simp; omega)]

/-- **Packing an honest carry loses nothing.** -/
theorem unp_pack (hd : 0 < d) (X : CU) (ℓ h : ℕ) (Pn : NP) (hy : Pn.y.length = X.D.wid h)
    (hc : Canon d (X.D.lv h) Pn.πs) (hsz : X.D.wid h + nodeSz d (X.D.lv h) ≤ ℓ) :
    unpNP d X h (packNP d X ℓ h Pn) = Pn := by
  have hl : (nodeEnts d (X.D.lv h) Pn.πs).length = nodeSz d (X.D.lv h) :=
    nodeEnts_len' _ _ hc.length_eq.symm
  obtain ⟨y, πs⟩ := Pn
  simp only at hy hc hl
  unfold unpNP packNP
  simp only [NP.mk.injEq]
  constructor
  · rw [List.take_take, min_eq_left (by omega), List.append_assoc, List.take_append_of_le_length (by simp [hy]),
      List.take_of_length_le (by simp [hy]), List.map_map]
    conv_rhs => rw [← List.map_id y]
    congr 1; funext b; exact b01_dec b
  · rw [List.drop_take, List.append_assoc, List.drop_left' (by simp [hy]), List.take_append,
      List.take_of_length_le (show (nodeEnts d (X.D.lv h) πs).length ≤ ℓ - X.D.wid h by omega),
      nodeOf_append _ _ _ (by omega), nodeOf_ents hd _ _ hc]

theorem clamp_pack (X : CU) (ℓ B h : ℕ) (Pn : NP) (hB : 1 ≤ B) (hv : ∀ v ∈ nodeEnts d (X.D.lv h) Pn.πs, |v| ≤ B) :
    clampL ℓ B (packNP d X ℓ h Pn) = packNP d X ℓ h Pn := by
  refine clampL_eq _ _ _ (packNP_len X ℓ h Pn) (fun x hx => ?_)
  unfold packNP at hx
  have hx' := List.mem_of_mem_take hx
  simp only [List.mem_append, List.mem_map, List.mem_replicate] at hx'
  rcases hx' with (⟨b, _, rfl⟩ | hx') | ⟨_, rfl⟩
  · cases b <;> simp [b01] <;> omega
  · have := hv x hx'; zify; exact this
  · simp

theorem mergedListQ_eq (hd : 0 < d) (W V : Mat) (B : ℕ) : ∀ (ss : List (Step × ℕ)) (Qs : ℕ → ℕ → ℕ → ℕ → Mat)
    (C0 C0' C1 C1' : Mat) (πs0 πs1 : List LPf), Box2 d C0 C0' → Box2 d C1 C1' →
    (∀ i < ss.length, Box3 d (Qs i) (hQ d W V (ss.getD i dSM).1.1 (tauOf (ss.getD i dSM).1.2) (ss.getD i dSM).1.2.length
      (ss.getD i dSM).2)) →
    mergedListQ d W V B ss Qs (chainC d W V C0 ss πs0) (chainC d W V C1 ss πs1) πs0 πs1 =
      mergedListC d W V B ss (chainC d W V C0' ss πs0) (chainC d W V C1' ss πs1) πs0 πs1
  | [], _, _, _, _, _, _, _, _, _, _ => by simp [chainC, mergedListQ, mergedListC]
  | (s, m) :: ss, Qs, C0, C0', C1, C1', π0 :: πs0, π1 :: πs1, h0, h1, hQ => by
    simp only [chainC, mergedListQ, mergedListC]
    rw [nmergeStep_congr hd W V _ (hQ 0 (by simp)) h0 h1,
      mergedListQ_eq hd W V B ss _ _ _ _ _ πs0 πs1 (box2_refl _) (box2_refl _) (fun i hi => hQ (i + 1) (by simp; omega))]
    rfl
  | (s, m) :: ss, Qs, C0, C0', C1, C1', [], πs1, _, _, _ => by simp [chainC, mergedListQ, mergedListC]
  | (s, m) :: ss, Qs, C0, C0', C1, C1', _ :: _, [], _, _, _ => by simp [chainC, mergedListQ, mergedListC]

/-- **The table merge is the merge**, when the tables are honest on the box. -/
theorem mergeNPT_eq (hd : 0 < d) (W V : Mat) (B : ℕ) (C : RTC) (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat) (U P : ℕ → ℕ → Mat)
    (h K : ℕ) (hh : h ≤ C.p) (hD : ∀ i < (levsM d C h).length, Box3 d (Dq h i) (digests d C W V h i))
    (hU : ∀ c ≤ C.p, Box2 d (U h c) (cU d W h c) ∧ Box2 d (P h c) (cP d W C.p h c)) (L R : NP) :
    mergeNPT d (cuOf d C) W V B Dq U P h K L R = mergeNPC d W V B C h K L R := by
  unfold mergeNPT mergeNPC nmergeNodeC
  simp only [cuOf, cdOf]
  congr 2
  exact mergedListQ_eq hd W V B _ _ _ _ _ _ _ _
    (by rw [icom_eq_T]; exact icomT_congr _ _ _ (fun c hc => (hU c hc).1) (fun c hc => (hU c hc).2))
    (by rw [icom_eq_T]; exact icomT_congr _ _ _ (fun c hc => (hU c hc).1) (fun c hc => (hU c hc).2))
    (fun i hi => hD i hi)

theorem leafNPT_eq (W V : Mat) (B : ℕ) (C : RTC) (t : ℕ) :
    leafNPT d (cuOf d C) W V B t = leafNPC d W V B C t := rfl

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_uph2 -/
section

/-! # Corollary 6.16, part 58: the word-level `Update` on honest states -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

/-! ### Binary increment -/

theorem dvd_of_bits (t : ℕ) : ∀ h, (∀ j < h, bit t j = true) → 2 ^ h ∣ t + 1
  | 0, _ => by simp
  | h + 1, hb => ((inc_facts t h (dvd_of_bits t h (fun j hj => hb j (by omega)))).1 (hb h (by omega))).1

/-- The first zero bit of `t`. -/
def fz (p t : ℕ) : ℕ := (List.range (p + 1)).findIdx (fun h => !bit t h)

theorem fz_spec (p t : ℕ) (ht : t < 2 ^ p) :
    fz p t ≤ p ∧ (∀ j < fz p t, bit t j = true) ∧ bit t (fz p t) = false := by
  have hp : bit t p = false := by
    simp only [bit, decide_eq_false_iff_not]; rw [Nat.div_eq_of_lt ht]; simp
  have hlt0 : fz p t < (List.range (p + 1)).length := by
    unfold fz
    exact List.findIdx_lt_length_of_exists ⟨p, by simp, by simp [hp]⟩
  have hlt : fz p t < p + 1 := by simpa using hlt0
  refine ⟨by omega, fun j hj => ?_, ?_⟩
  · have := List.not_of_lt_findIdx hj
    simp only [List.getElem_range, Bool.not_eq_eq_eq_not, Bool.not_true] at this
    simpa using this
  · have := List.findIdx_getElem (w := hlt0)
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
    convert this using 2
    exact (List.getElem_range _).symm

theorem fz_facts (p t : ℕ) (ht : t < 2 ^ p) :
    (∀ h ≤ fz p t, 2 ^ h ∣ t + 1) ∧ (∀ j < fz p t, bit (t + 1) j = false) ∧ bit (t + 1) (fz p t) = true ∧
      (∀ h, fz p t < h → (t + 1) / 2 ^ h = t / 2 ^ h) := by
  obtain ⟨_, hb, h0⟩ := fz_spec p t ht
  have hdv : ∀ h ≤ fz p t, 2 ^ h ∣ t + 1 := fun h hh => dvd_of_bits t h (fun j hj => hb j (by omega))
  have hnd : ¬ 2 ^ (fz p t + 1) ∣ t + 1 := ((inc_facts t _ (hdv _ le_rfl)).2 h0).1
  refine ⟨hdv, fun j hj => ((inc_facts t j (hdv j hj.le)).1 (hb j hj)).2.1, ((inc_facts t _ (hdv _ le_rfl)).2 h0).2,
    fun h hh => (noinc_facts t h (fun hd => hnd (Nat.dvd_trans (pow_dvd_pow 2 hh) hd))).2⟩

theorem bit_succ_hi (p t : ℕ) (ht : t < 2 ^ p) (h : ℕ) (hh : fz p t < h) : bit (t + 1) h = bit t h := by
  simp only [bit, (fz_facts p t ht).2.2.2 h hh]

/-! ### Honest states: presence bits and stored slots -/

theorem getD_headD (st : List Bool) (o S : ℕ) (hS : 0 < S) : ((st.drop o).take S).headD false = st.getD o false := by
  rcases hl : st.drop o with _ | ⟨x, l⟩
  · have h0 : st.length - o = 0 := by simpa using congrArg List.length hl
    have : st.length ≤ o := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]
  · have := congrArg (fun l => l[0]?) hl
    simp only [List.getElem?_drop, add_zero] at this
    rw [List.take_cons hS]; simp [List.getD_eq_getElem?_getD, this]

section
variable {d w : ℕ} {C : RTC}

theorem slotsH_getD (W V : Mat) (t h : ℕ) (hh : h ≤ C.p) :
    (slotsH d W V C t).getD h none = if bit t h then some (hnode d W V C h (t / 2 ^ h - 1)) else none := by
  simp only [slotsH, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show h < C.p + 1 by omega),
    Option.map_some, Option.getD_some]

theorem presence_honest (ℓ t : ℕ) (W V : Mat) (hS : ∀ h ≤ C.p, ∀ Q, (slotsH d W V C t).getD h none = some Q → GoodNP d w C h Q)
    (h : ℕ) (hh : h ≤ C.p) : (encS d w C ℓ t (slotsH d W V C t)).getD (offs d w C h) false = bit t h := by
  rw [← getD_headD _ _ (slotLen d w C h) (by unfold slotLen; omega), slice_encS ℓ t _ hS h hh, slotsH_getD W V t h hh]
  split_ifs with hb
  · simp [encSlot, hb]
  · simp [encSlot] at hb ⊢; exact hb

theorem slotNP_honest (hd : 0 < d) (hw : 1 ≤ w) (ℓ t : ℕ) (W V : Mat)
    (hS : ∀ h ≤ C.p, ∀ Q, (slotsH d W V C t).getD h none = some Q → GoodNP d w C h Q)
    (h : ℕ) (hh : h ≤ C.p) (hb : bit t h = true) :
    slotNP d w (cuOf d C) (encS d w C ℓ t (slotsH d W V C t)) h = hnode d W V C h (t / 2 ^ h - 1) := by
  set st := encS d w C ℓ t (slotsH d W V C t)
  have hQ : (slotsH d W V C t).getD h none = some (hnode d W V C h (t / 2 ^ h - 1)) := by
    rw [slotsH_getD W V t h hh, if_pos hb]
  have hdec : decSlot d w C h ((st.drop (offs d w C h)).take (slotLen d w C h)) = some (hnode d W V C h (t / 2 ^ h - 1)) := by
    rw [slice_encS ℓ t _ hS h hh, hQ]
    exact decSlot_enc hd hw h _ (fun Q hQ' => by cases hQ'; exact hS h hh _ hQ)
  obtain ⟨hy, hl, he⟩ := decSlot_eq h st _ hdec
  unfold slotNP
  simp only [cuOf, cdOf]
  have ho : offsG d w ⟨C.p, C.width, levsM d C, C.size⟩ h = offs d w C h := rfl
  rw [ho, ← hy]
  congr 1
  apply List.ext_getElem (by simp only [List.length_map, List.length_range]; exact hl.symm)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range]
  have := he i h1
  rw [List.getD_eq_getElem _ _ (by omega)] at this
  exact this.symm

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_uph3 -/
section

/-! # Corollary 6.16, part 59: **the word-level `Update` is correct on honest states** -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

theorem findIdx_congr {α : Type} (f g : α → Bool) : ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.findIdx f = l.findIdx g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.findIdx_cons]
    rw [h a (by simp), findIdx_congr f g l (fun x hx => h x (by simp [hx]))]

theorem take_pad (x : List Bool) (ℓ : ℕ) (hx : x.length ≤ ℓ) :
    (x ++ List.replicate ℓ false).take ℓ = x ++ List.replicate (ℓ - x.length) false := by
  rw [List.take_append, List.take_of_length_le hx, List.take_replicate, min_eq_left (by omega)]

section
variable {d w : ℕ} {C : RTC}

theorem offsG_cuOf (h : ℕ) : offsG d w (cuOf d C).D h = offs d w C h := rfl
theorem slotLenG_cuOf (h : ℕ) : slotLenG d w (cuOf d C).D h = slotLen d w C h := rfl

theorem slot_fits (hw : 1 ≤ w) (ℓ : ℕ) (hℓ : offs d w C (C.p + 1) ≤ ℓ) (h : ℕ) (hh : h ≤ C.p) :
    C.width h + nodeSz d (levsM d C h) ≤ ℓ := by
  have h1 := offs_succ (d := d) (w := w) (C := C) h
  have h2 := offs_mono (d := d) (w := w) (C := C) (show h + 1 ≤ C.p + 1 by omega)
  have h3 : nodeSz d (levsM d C h) ≤ nodeSz d (levsM d C h) * w := Nat.le_mul_of_pos_right _ hw
  unfold slotLen at h1
  omega

theorem pack_y (X : CU) (ℓ h : ℕ) (Pn : NP) (hy : Pn.y.length = X.D.wid h) (hsz : X.D.wid h ≤ ℓ) :
    ((packNP d X ℓ h Pn).take (X.D.wid h)).map (fun v => decide (v = 1)) = Pn.y := by
  unfold packNP
  rw [List.take_take, min_eq_left hsz, List.append_assoc, List.take_append_of_le_length (by simp [hy]),
    List.take_of_length_le (by simp [hy]), List.map_map]
  conv_rhs => rw [← List.map_id Pn.y]
  congr 1; funext b; exact b01_dec b

theorem pack_ents (X : CU) (ℓ h : ℕ) (Pn : NP) (hy : Pn.y.length = X.D.wid h)
    (hl : (nodeEnts d (X.D.lv h) Pn.πs).length = nodeSz d (X.D.lv h)) (hsz : X.D.wid h + nodeSz d (X.D.lv h) ≤ ℓ) :
    ((packNP d X ℓ h Pn).drop (X.D.wid h)).take (nodeSz d (X.D.lv h)) = nodeEnts d (X.D.lv h) Pn.πs := by
  unfold packNP
  rw [List.drop_take, List.append_assoc, List.drop_left' (by simp [hy]), List.take_take, min_eq_left (by omega),
    List.take_left' hl]

variable (hd : 0 < d) (hw : 1 ≤ w) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V) (hW : Bin W) (hV : Bin V)
  (B ℓ : ℕ) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B)
  (hBw : B < 2 ^ (w - 1)) (hℓ : offs d w C (C.p + 1) ≤ ℓ) (t : ℕ) (ht : t < 2 ^ C.p)

include hd hWs hVs hW hV hC hL hB hBw ht in
theorem hstar_honest :
    hstar d w (cuOf d C) (encS d w C ℓ t (slotsH d W V C t)) = fz C.p t := by
  have hS := good_honest (w := w) hd W V hWs hVs hW hV B hC hL hB hBw t ht.le
  unfold hstar fz
  refine findIdx_congr _ _ _ (fun h hh => ?_)
  rw [List.mem_range] at hh
  change h < C.p + 1 at hh
  change (!(encS d w C ℓ t (slotsH d W V C t)).getD (offs d w C h) false) = !bit t h
  rw [presence_honest ℓ t W V hS h (by omega)]

include hd hWs hVs hW hV hC hL hB hBw ht in
theorem actv_honest (h : ℕ) (hh : h ≤ C.p) :
    actv d w (cuOf d C) (encS d w C ℓ t (slotsH d W V C t)) h = decide (h < fz C.p t) := by
  have hS := good_honest (w := w) hd W V hWs hVs hW hV B hC hL hB hBw t ht.le
  obtain ⟨_, hb, h0⟩ := fz_spec C.p t ht
  unfold actv
  by_cases hlt : h < fz C.p t
  · rw [decide_eq_true hlt, List.all_eq_true]
    intro h' hh'
    rw [List.mem_range] at hh'
    change (encS d w C ℓ t (slotsH d W V C t)).getD (offs d w C h') false = true
    rw [presence_honest ℓ t W V hS h' (by omega)]
    exact hb h' (by omega)
  · rw [decide_eq_false hlt, List.all_eq_false]
    refine ⟨fz C.p t, List.mem_range.2 (by omega), ?_⟩
    change ¬ (encS d w C ℓ t (slotsH d W V C t)).getD (offs d w C (fz C.p t)) false = true
    rw [presence_honest ℓ t W V hS _ (by omega), h0]
    simp

include hd hw hWs hVs hW hV hC hL hB hBw hℓ ht in
/-- **The carry loop on an honest state**: up to the first zero bit it carries the honest node. -/
theorem carry_honest (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat) (U P : ℕ → ℕ → Mat)
    (hD : ∀ h ≤ C.p, ∀ i < (levsM d C h).length, Box3 d (Dq h i) (digests d C W V h i))
    (hU : ∀ h ≤ C.p, ∀ c ≤ C.p, Box2 d (U h c) (cU d W h c) ∧ Box2 d (P h c) (cP d W C.p h c)) :
    carry d w (cuOf d C) W V B ℓ Dq U P (encS d w C ℓ t (slotsH d W V C t)) t =
      packNP d (cuOf d C) ℓ (fz C.p t) (hnode d W V C (fz C.p t) ((t + 1) / 2 ^ fz C.p t - 1)) := by
  set st := encS d w C ℓ t (slotsH d W V C t) with hst
  have hS := good_honest (w := w) hd W V hWs hVs hW hV B hC hL hB hBw t ht.le
  obtain ⟨hfz, hb, _⟩ := fz_spec C.p t ht
  obtain ⟨hdv, -, -, -⟩ := fz_facts C.p t ht
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (Sz_facts hd _).2.2.2.2.2)) hB
  have hgood := fun h hh K => hnode_good (h := h) (K := K) hd W V hWs hVs hW hV B C hC hL hB hh
  set f := carryOp d w (cuOf d C) W V B ℓ Dq U P st t with hf
  -- up to `fz`
  have hlow : ∀ n, n ≤ fz C.p t → (List.range n).foldl f (clampL ℓ B (packNP d (cuOf d C) ℓ 0
      (leafNPT d (cuOf d C) W V B t))) = packNP d (cuOf d C) ℓ n (hnode d W V C n ((t + 1) / 2 ^ n - 1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [List.range_zero, List.foldl_nil, leafNPT_eq, leafNPC_honest hd W V hWs hVs hW hV B C hC hL hB t]
      simp only [pow_zero, Nat.div_one, Nat.add_sub_cancel]
      exact clamp_pack _ ℓ B 0 _ hB1 (hgood 0 (Nat.zero_le _) t).2.2
    | succ n ih =>
      intro hn
      have hnp : n ≤ C.p := by omega
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil, hf]
      unfold carryOp
      rw [actv_honest hd W V hWs hVs hW hV B ℓ hC hL hB hBw t ht n hnp, if_pos (decide_eq_true (by omega))]
      have hbn := hb n (by omega)
      obtain ⟨d1, -, d3, d4⟩ := (inc_facts t n (hdv n (by omega))).1 hbn
      obtain ⟨gy, gc, _⟩ := hgood n hnp ((t + 1) / 2 ^ n - 1)
      rw [slotNP_honest hd hw ℓ t W V hS n hnp hbn,
        unp_pack hd (cuOf d C) ℓ n _ gy gc (slot_fits hw ℓ hℓ n hnp),
        mergeNPT_eq hd W V B C Dq U P n _ hnp (hD n hnp) (hU n hnp), ← d3, ← d4,
        mergeNPC_honest hd W V hWs hVs hW hV B C hC hL hB n _ (by omega)]
      exact clamp_pack _ ℓ B (n + 1) _ hB1 (hgood (n + 1) (by omega) _).2.2
  -- above `fz` nothing changes
  have hhigh : ∀ k, fz C.p t + k ≤ C.p + 1 → (List.range (fz C.p t + k)).foldl f (clampL ℓ B (packNP d (cuOf d C) ℓ 0
      (leafNPT d (cuOf d C) W V B t))) = packNP d (cuOf d C) ℓ (fz C.p t)
        (hnode d W V C (fz C.p t) ((t + 1) / 2 ^ fz C.p t - 1)) := by
    intro k
    induction k with
    | zero => intro _; exact hlow _ le_rfl
    | succ k ih =>
      intro hk
      rw [← add_assoc, List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil, hf]
      unfold carryOp
      rw [actv_honest hd W V hWs hVs hW hV B ℓ hC hL hB hBw t ht _ (by omega), if_neg (by simp)]
  unfold carry
  have := hhigh (C.p + 1 - fz C.p t) (by omega)
  rwa [show fz C.p t + (C.p + 1 - fz C.p t) = C.p + 1 by omega] at this

include hd hw hWs hVs hW hV hC hL hB hBw hℓ ht in
/-- **`slotOut` rebuilds the honest slot at time `t + 1`.** -/
theorem slotOut_honest (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat) (U P : ℕ → ℕ → Mat)
    (hD : ∀ h ≤ C.p, ∀ i < (levsM d C h).length, Box3 d (Dq h i) (digests d C W V h i))
    (hU : ∀ h ≤ C.p, ∀ c ≤ C.p, Box2 d (U h c) (cU d W h c) ∧ Box2 d (P h c) (cP d W C.p h c))
    (h : ℕ) (hh : h ≤ C.p) :
    slotOut d w (cuOf d C) W V B ℓ Dq U P (encS d w C ℓ t (slotsH d W V C t)) t h =
      encSlot d w C h ((slotsH d W V C (t + 1)).getD h none) := by
  have hS := good_honest (w := w) hd W V hWs hVs hW hV B hC hL hB hBw t ht.le
  obtain ⟨hfz, _, _⟩ := fz_spec C.p t ht
  obtain ⟨_, hlo, hmid, hhi⟩ := fz_facts C.p t ht
  unfold slotOut
  rw [hstar_honest hd W V hWs hVs hW hV B ℓ hC hL hB hBw t ht, slotsH_getD W V (t + 1) h hh]
  rcases lt_trichotomy h (fz C.p t) with hlt | rfl | hgt
  · rw [if_pos hlt, if_neg (by rw [hlo h hlt]; simp), slotLenG_cuOf]
    simp only [encSlot, slotLen]
    rw [show 1 + C.width h + nodeSz d (levsM d C h) * w = (C.width h + nodeSz d (levsM d C h) * w) + 1 by ring,
      List.replicate_succ]
  · rw [if_neg (lt_irrefl _), if_pos rfl, if_pos hmid,
      carry_honest hd hw W V hWs hVs hW hV B ℓ hC hL hB hBw hℓ t ht Dq U P hD hU]
    obtain ⟨gy, gc, _⟩ := hnode_good hd W V hWs hVs hW hV B C hC hL hB _ ((t + 1) / 2 ^ fz C.p t - 1) hh
    have hfit := slot_fits hw ℓ hℓ _ hh
    simp only [encSlot]
    rw [pack_y (cuOf d C) ℓ _ _ gy (by change C.width _ ≤ ℓ; omega),
      pack_ents (cuOf d C) ℓ _ _ gy (nodeEnts_len' _ _ gc.length_eq.symm) hfit]
    rfl
  · rw [if_neg (by omega), if_neg (by omega), offsG_cuOf, slotLenG_cuOf, slice_encS ℓ t _ hS h hh,
      slotsH_getD W V t h hh, bit_succ_hi C.p t ht h hgt, hhi h hgt]

include hd hw hWs hVs hW hV hC hL hB hBw hℓ ht in
/-- **The word-level `Update` maps the honest state at `t` to the honest state at `t + 1`.** -/
theorem updW_honest (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat) (U P : ℕ → ℕ → Mat)
    (hD : ∀ h ≤ C.p, ∀ i < (levsM d C h).length, Box3 d (Dq h i) (digests d C W V h i))
    (hU : ∀ h ≤ C.p, ∀ c ≤ C.p, Box2 d (U h c) (cU d W h c) ∧ Box2 d (P h c) (cP d W C.p h c)) :
    updW d w (cuOf d C) W V B ℓ Dq U P (encS d w C ℓ t (slotsH d W V C t)) =
      encS d w C ℓ (t + 1) (slotsH d W V C (t + 1)) := by
  have hS := good_honest (w := w) hd W V hWs hVs hW hV B hC hL hB hBw t ht.le
  have hS1 := good_honest (w := w) hd W V hWs hVs hW hV B hC hL hB hBw (t + 1) ht
  have hT : decTG (cuOf d C).D (encS d w C ℓ t (slotsH d W V C t)) = t :=
    decT_encS ℓ t _ (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hbody : (List.range (C.p + 1)).flatMap (slotOut d w (cuOf d C) W V B ℓ Dq U P
      (encS d w C ℓ t (slotsH d W V C t)) t) = body d w C (slotsH d W V C (t + 1)) := by
    unfold body
    rw [List.flatMap_def]
    congr 1
    refine List.map_congr_left (fun h hh => ?_)
    exact slotOut_honest hd hw W V hWs hVs hW hV B ℓ hC hL hB hBw hℓ t ht Dq U P hD hU h
      (by rw [List.mem_range] at hh; omega)
  have hlen : (bitsBE (C.p + 1) (t + 1) ++ body d w C (slotsH d W V C (t + 1))).length ≤ ℓ := by
    rw [List.length_append, bitsBE_len, body_len _ hS1]
    have : C.p + 1 ≤ offs d w C (C.p + 1) := by simp [offs]
    omega
  unfold updW
  rw [if_pos (by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨encS_len ℓ t _ hS hℓ, hℓ⟩, by rw [hT]; exact ht⟩)]
  rw [hT]
  change ((bitsBE (C.p + 1) (t + 1) ++ (List.range (C.p + 1)).flatMap (slotOut d w (cuOf d C) W V B ℓ Dq U P
      (encS d w C ℓ t (slotsH d W V C t)) t)) ++ List.replicate ℓ false).take ℓ = _
  rw [hbody, take_pad _ ℓ hlen]
  rfl

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_up1 -/
section

/-! # Corollary 6.16, part 60: towards a polynomial-time `Update` — list forms

`Update` only has to be polynomial-time and correct on honest states (uniqueness never uses it).
This part rewrites the pieces of `NMerge` as index-wise lists:
* `mergedListQ`, `chainC`, `nodeEnts` and `hcanC` as `List.range`-maps;
* the inputs of the fresh steps materialized as blocks of a flat list (`frFold`). -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

/-- A list as a vector (zero beyond its length). -/
def vecOf (xs : List ℤ) : Vec := fun l => xs.getD l 0

/-- The first `M` entries of a vector. -/
def matL (M : ℕ) (X : Vec) : List ℤ := (List.range M).map X

theorem matL_len (M : ℕ) (X : Vec) : (matL M X).length = M := by simp [matL]

theorem getD_matL (M : ℕ) (X : Vec) (c : ℕ) : (matL M X).getD c 0 = if c < M then X c else 0 := by
  unfold matL
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem vecOf_matL (M : ℕ) (X : Vec) (hX : ∀ l, M ≤ l → X l = 0) : vecOf (matL M X) = X := by
  funext l; unfold vecOf; rw [getD_matL]; split_ifs with h
  · rfl
  · exact (hX l (by omega)).symm

section
variable (d : ℕ)

/-- The inputs of the steps of `hcanC`. -/
def xcs (ss : List (Step × ℕ)) (X : Vec) : ℕ → Vec
  | 0 => X
  | j + 1 => bwS d (ss.getD j dSM).1 (clampV (len d (gOf (ss.getD j dSM))) (xcs ss X j))

/-- The `j`-th proof of `hcanC`. -/
def hcanCj (W V : Mat) (B : ℕ) (ss : List (Step × ℕ)) (X : Vec) (j : ℕ) : LPf :=
  clampLP d B (gOf (ss.getD j dSM)) (canonP d (gOf (ss.getD j dSM))
    (toLPf (hP d W V (ss.getD j dSM).1.1 (tauOf (ss.getD j dSM).1.2) (ss.getD j dSM).1.2.length (ss.getD j dSM).2
      (clampV (len d (gOf (ss.getD j dSM))) (xcs d ss X j)))))

/-- A block of a flat list. -/
def blk (M : ℕ) (acc : List ℤ) (j : ℕ) : List ℤ := (acc.drop (j * M)).take M

/-- The next input block. -/
def frNext (M : ℕ) (ss : List (Step × ℕ)) (acc : List ℤ) (j : ℕ) : List ℤ :=
  matL M (bwS d (ss.getD j dSM).1 (clampV (len d (gOf (ss.getD j dSM))) (vecOf (blk M acc j))))

def frOp (M E : ℕ) (ss : List (Step × ℕ)) (acc : List ℤ) (j : ℕ) : List ℤ :=
  ((acc.take ((j + 1) * M) ++ frNext d M ss acc j) ++ List.replicate E 0).take E

def frInit (E : ℕ) (X0 : List ℤ) : List ℤ := (X0 ++ List.replicate E 0).take E

/-- **All inputs of a chain, as blocks of one list.** -/
def frFold (M : ℕ) (ss : List (Step × ℕ)) (X0 : List ℤ) : List ℤ :=
  (List.range (ss.length - 1)).foldl (fun acc j => clampL (ss.length * M) 1 (frOp d M (ss.length * M) ss acc j))
    (clampL (ss.length * M) 1 (frInit (ss.length * M) X0))

end

section
variable {d : ℕ}

theorem xcs_cons (sm : Step × ℕ) (ss : List (Step × ℕ)) (X : Vec) : ∀ j,
    xcs d (sm :: ss) X (j + 1) = xcs d ss (bwS d sm.1 (clampV (len d (gOf sm)) X)) j
  | 0 => rfl
  | j + 1 => by
    show bwS d ((sm :: ss).getD (j + 1) dSM).1 (clampV (len d (gOf ((sm :: ss).getD (j + 1) dSM)))
      (xcs d (sm :: ss) X (j + 1))) = _
    rw [xcs_cons sm ss X j, List.getD_cons_succ]; rfl

/-- **`hcanC` index-wise.** -/
theorem hcanC_map (W V : Mat) (B : ℕ) : ∀ (ss : List (Step × ℕ)) (X : Vec),
    hcanC d W V B ss X = (List.range ss.length).map (hcanCj d W V B ss X)
  | [], _ => rfl
  | (s, m) :: ss, X => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [hcanC]
    congr 1
    rw [hcanC_map W V B ss]
    refine List.map_congr_left (fun j _ => ?_)
    simp only [Function.comp_apply, hcanCj, List.getD_cons_succ]
    rw [xcs_cons (s, m) ss X j]
    rfl

theorem range_succ_flatMap {β : Type} (n : ℕ) (f : ℕ → List β) :
    (List.range (n + 1)).flatMap f = f 0 ++ (List.range n).flatMap (fun i => f (i + 1)) := by
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]

/-- **`nodeEnts` index-wise.** -/
theorem nodeEnts_flatMap : ∀ (ss : List (Step × ℕ)) (πs : List LPf), πs.length = ss.length →
    nodeEnts d ss πs = (List.range ss.length).flatMap (fun i => stepEnts d (gOf (ss.getD i dSM)) (πs.getD i dLP))
  | [], _, _ => by simp [nodeEnts]
  | sm :: ss, [], h => by simp at h
  | sm :: ss, π :: πs, h => by
    rw [List.length_cons, range_succ_flatMap]
    simp only [nodeEnts, List.zipWith_cons_cons, List.flatten_cons, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    exact nodeEnts_flatMap ss πs (by simpa using h)

theorem nodeEnts_append : ∀ (A A' : List (Step × ℕ)) (P P' : List LPf), P.length = A.length →
    nodeEnts d (A ++ A') (P ++ P') = nodeEnts d A P ++ nodeEnts d A' P'
  | [], _, [], _, _ => by simp [nodeEnts]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | sm :: A, A', π :: P, P', h => by
    simp only [List.cons_append, nodeEnts, List.zipWith_cons_cons, List.flatten_cons, List.append_assoc]
    congr 1
    exact nodeEnts_append A A' P P' (by simpa using h)

/-- **`mergedListQ` index-wise.** -/
theorem mergedListQ_map (W V : Mat) (B : ℕ) : ∀ (ss : List (Step × ℕ)) (Qs : ℕ → ℕ → ℕ → ℕ → Mat)
    (cs0 cs1 : List Mat) (πs0 πs1 : List LPf), cs0.length = ss.length → cs1.length = ss.length →
    πs0.length = ss.length → πs1.length = ss.length →
    mergedListQ d W V B ss Qs cs0 cs1 πs0 πs1 = (List.range ss.length).map (fun i =>
      clampLP d B (gOf (ss.getD i dSM) + 1) (nmergeStep d W V (gOf (ss.getD i dSM)) (Qs i) (cs0.getD i 0) (cs1.getD i 0)
        (πs0.getD i dLP) (πs1.getD i dLP)))
  | [], _, _, _, _, _, _, _, _, _ => by simp [mergedListQ]
  | (s, m) :: ss, Qs, c0 :: cs0, c1 :: cs1, π0 :: πs0, π1 :: πs1, h1, h2, h3, h4 => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [mergedListQ]
    congr 1
    rw [mergedListQ_map W V B ss _ cs0 cs1 πs0 πs1 (by simpa using h1) (by simpa using h2) (by simpa using h3)
      (by simpa using h4)]
    rfl
  | _ :: _, _, [], _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, _, _ :: _, [], _, _, _, h2, _, _ => by simp at h2
  | _ :: _, _, _ :: _, _ :: _, [], _, _, _, h3, _ => by simp at h3
  | _ :: _, _, _ :: _, _ :: _, _ :: _, [], _, _, _, h4 => by simp at h4

theorem chainC_len (W V : Mat) : ∀ (C0 : Mat) (ss : List (Step × ℕ)) (πs : List LPf), πs.length = ss.length →
    (chainC d W V C0 ss πs).length = ss.length
  | _, [], _, _ => by simp [chainC]
  | _, _ :: _, [], h => by simp at h
  | C0, (s, m) :: ss, π :: πs, h => by
    simp only [chainC, List.length_cons]; rw [chainC_len W V _ ss πs (by simpa using h)]

/-- **`chainC` index-wise.** -/
theorem chainC_getD (W V : Mat) : ∀ (C0 : Mat) (ss : List (Step × ℕ)) (πs : List LPf), πs.length = ss.length →
    ∀ i < ss.length, (chainC d W V C0 ss πs).getD i 0 = cinF d W V C0 ss (fun j => πs.getD j dLP) i
  | _, [], _, _, i, hi => by simp at hi
  | _, _ :: _, [], h, _, _ => by simp at h
  | C0, (s, m) :: ss, π :: πs, h, 0, _ => by simp [chainC, cinF]
  | C0, (s, m) :: ss, π :: πs, h, i + 1, hi => by
    simp only [chainC, List.getD_cons_succ]
    rw [chainC_getD W V _ ss πs (by simpa using h) i (by simpa using hi)]
    unfold cinF
    rcases i with _ | i
    · simp [gOf]
    · simp

/-! ### Zero beyond a block -/

theorem bwS_zero (hd : 0 < d) (s : Step) (X : Vec) (hX : ∀ l, len d s.1 ≤ l → X l = 0) :
    ∀ l, L0 d ≤ l → bwS d s X l = 0 := by
  intro l hl
  have hL := L0_pos hd
  have h1 : 1 ≤ l / L0 d := (Nat.le_div_iff_mul_le hL).2 (by omega)
  have hsh : len d s.1 ≤ l / L0 d * len d s.1 := Nat.le_mul_of_pos_left _ h1
  simp only [bwS, bw, lout, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vsh]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [hX _ (by omega)]; ring

theorem clampV_zero (n M : ℕ) (X : Vec) (hX : ∀ l, M ≤ l → X l = 0) : ∀ l, M ≤ l → clampV n X l = 0 := by
  intro l hl; unfold clampV; split_ifs
  · exact hX l hl
  · rfl

/-! ### The block fold -/

theorem getD_take' (l : List ℤ) (E n : ℕ) : (l.take E).getD n 0 = if n < E then l.getD n 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> simp

theorem getD_append' (A B : List ℤ) (n : ℕ) :
    (A ++ B).getD n 0 = if n < A.length then A.getD n 0 else B.getD (n - A.length) 0 := by
  split_ifs with h
  · exact List.getD_append _ _ _ _ h
  · exact List.getD_append_right _ _ _ _ (by omega)

theorem getD_rep0 (E n : ℕ) : (List.replicate E (0 : ℤ)).getD n 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl

theorem vecOf_blk (M : ℕ) (acc : List ℤ) (j : ℕ) :
    vecOf (blk M acc j) = fun c => if c < M then acc.getD (j * M + c) 0 else 0 := by
  funext c; unfold vecOf blk
  rw [getD_take']
  split_ifs
  · simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  · rfl

theorem frOp_getD (M E : ℕ) (ss : List (Step × ℕ)) (acc : List ℤ) (j : ℕ) (hacc : (j + 1) * M ≤ acc.length)
    (n : ℕ) (hn : n < E) :
    (frOp d M E ss acc j).getD n 0 = if n < (j + 1) * M then acc.getD n 0
      else if n < (j + 2) * M then (frNext d M ss acc j).getD (n - (j + 1) * M) 0 else 0 := by
  unfold frOp
  have hl1 : (acc.take ((j + 1) * M)).length = (j + 1) * M := by simp; omega
  have hl2 : (frNext d M ss acc j).length = M := matL_len _ _
  have e2 : (j + 2) * M = (j + 1) * M + M := by ring
  rw [getD_take', if_pos hn, getD_append', List.length_append, hl1, hl2, getD_append', hl1]
  by_cases h1 : n < (j + 1) * M
  · have h3 : n < (j + 1) * M + M := by omega
    simp only [h1, h3, if_true, getD_take']
  · by_cases h2 : n < (j + 2) * M
    · have h3 : n < (j + 1) * M + M := by omega
      simp only [h1, h2, h3, if_true, if_false]
    · have h3 : ¬ n < (j + 1) * M + M := by omega
      simp only [h1, h2, h3, if_false, getD_rep0]

/-- **The block fold computes the inputs of the chain**, when they vanish beyond `M` and are bounded by `1`. -/
theorem frFold_blk (M : ℕ) (ss : List (Step × ℕ)) (X0 : List ℤ) (hX0 : X0.length = M) (hn : 1 ≤ ss.length)
    (hz : ∀ j < ss.length, ∀ l, M ≤ l → xcs d ss (vecOf X0) j l = 0)
    (hb : ∀ j < ss.length, ∀ l < M, (xcs d ss (vecOf X0) j l).natAbs ≤ 1) :
    ∀ j < ss.length, vecOf (blk M (frFold d M ss X0) j) = xcs d ss (vecOf X0) j := by
  set n := ss.length
  set E := n * M
  -- the invariant after `k` steps
  have key : ∀ k, k + 1 ≤ n → ((List.range k).foldl (fun acc j => clampL E 1 (frOp d M E ss acc j))
      (clampL E 1 (frInit E X0))).length = E ∧
      ∀ j ≤ k, ∀ c < M, ((List.range k).foldl (fun acc j => clampL E 1 (frOp d M E ss acc j))
        (clampL E 1 (frInit E X0))).getD (j * M + c) 0 = xcs d ss (vecOf X0) j c := by
    intro k
    induction k with
    | zero =>
      intro _
      have hlen : (frInit E X0).length = E := by
        unfold frInit; simp only [List.length_take, List.length_append, List.length_replicate]; omega
      have hcl : clampL E 1 (frInit E X0) = frInit E X0 := by
        refine clampL_eq _ _ _ hlen (fun x hx => ?_)
        unfold frInit at hx
        rcases List.mem_append.1 (List.mem_of_mem_take hx) with hx | hx
        · obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hx
          have := hb 0 (by omega) c (by omega)
          simp only [xcs, vecOf, List.getD_eq_getElem _ _ hc] at this
          exact this
        · rw [(List.mem_replicate.1 hx).2]; simp
      simp only [List.range_zero, List.foldl_nil, hcl]
      refine ⟨hlen, fun j hj c hc => ?_⟩
      obtain rfl : j = 0 := by omega
      have hME : M ≤ E := Nat.le_mul_of_pos_left M hn
      unfold frInit
      rw [zero_mul, zero_add, getD_take' _ _ _, if_pos (by omega), getD_append', if_pos (by omega)]
      rfl
    | succ k ih =>
      intro hk
      obtain ⟨hl, hv⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range k).foldl (fun acc j => clampL E 1 (frOp d M E ss acc j)) (clampL E 1 (frInit E X0))
      have hacc : (k + 1) * M ≤ acc.length := by rw [hl]; exact Nat.mul_le_mul_right _ (by omega)
      have hblk : vecOf (blk M acc k) = xcs d ss (vecOf X0) k := by
        rw [vecOf_blk]; funext c
        split_ifs with hc
        · exact hv k le_rfl c hc
        · exact (hz k (by omega) c (by omega)).symm
      have hnext : ∀ c < M, (frNext d M ss acc k).getD c 0 = xcs d ss (vecOf X0) (k + 1) c := by
        intro c hc; unfold frNext; rw [getD_matL, if_pos hc, hblk]; rfl
      have hlen : (frOp d M E ss acc k).length = E := by
        unfold frOp; simp only [List.length_take, List.length_append, List.length_replicate]; omega
      have hcl : clampL E 1 (frOp d M E ss acc k) = frOp d M E ss acc k := by
        refine clampL_eq _ _ _ hlen (fun x hx => ?_)
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
        rw [hlen] at hq
        rw [← List.getD_eq_getElem _ 0 (by rw [hlen]; exact hq), frOp_getD M E ss acc k hacc q hq]
        have e2 : (k + 2) * M = (k + 1) * M + M := by ring
        split_ifs with h1 h2
        · have hmem : acc.getD q 0 ∈ acc := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          exact foldl_clamp_bound E 1 (fun T y => frOp d M E ss T y) _ _ (clampL_bound _ _ _) _ hmem
        · rw [hnext _ (by omega)]; exact hb (k + 1) (by omega) _ (by omega)
        · simp
      rw [hcl]
      refine ⟨hlen, fun j hj c hc => ?_⟩
      have hjM : j * M + c < E := by
        calc j * M + c < (j + 1) * M := by nlinarith
          _ ≤ n * M := Nat.mul_le_mul_right _ (by omega)
      rw [frOp_getD M E ss acc k hacc _ hjM]
      have e2 : (k + 2) * M = (k + 1) * M + M := by ring
      rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
      · have : (j + 1) * M ≤ (k + 1) * M := Nat.mul_le_mul_right _ hjk
        rw [if_pos (by nlinarith)]; exact hv j (by omega) c hc
      · obtain rfl : j = k + 1 := by omega
        rw [if_neg (by omega), if_pos (by omega), show (k + 1) * M + c - (k + 1) * M = c by omega]
        exact hnext c hc
  intro j hj
  obtain ⟨_, hv⟩ := key (n - 1) (by omega)
  rw [vecOf_blk]; funext c
  split_ifs with hc
  · exact hv j (by omega) c hc
  · exact (hz j hj c (by omega)).symm

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_up2 -/
section

/-! # Corollary 6.16, part 61: the packed merge `mergeP`

`mergeP` computes the packed parent proof from the state slot (left child) and the packed carry
(right child) by index-wise formulas only. On honest data it is `packNP (h + 1) (mergeNPT …)`. -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

section
variable (d w : ℕ) (X : CU) (W V : Mat) (B ℓ : ℕ) (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat) (U P : ℕ → ℕ → Mat)

/-- The reader of the `i`-th stored proof of a packed carry at height `h`. -/
def πR (h : ℕ) (acc : List ℤ) (i : ℕ) : LPf :=
  stepOf d (gOf ((X.D.lv h).getD i dSM))
    (((acc.drop (X.D.wid h)).drop (preSz d (X.D.lv h) i)).take (stepSz d (gOf ((X.D.lv h).getD i dSM))))

def yLs (st : List Bool) (h : ℕ) : List Bool := (st.drop (offsG d w X.D h + 1)).take (X.D.wid h)
def yRs (h : ℕ) (acc : List ℤ) : List Bool := (acc.take (X.D.wid h)).map (fun v => decide (v = 1))

/-- The fresh steps above height `h`. -/
def frSS (h : ℕ) : List (Step × ℕ) := (X.fresh h).map (fun s => (s, 0))

/-- The merged part of the parent's entries. -/
def entsM (st : List Bool) (t h : ℕ) (acc : List ℤ) : List ℤ :=
  (List.range (X.D.lv h).length).flatMap (fun i =>
    stepEnts d (gOf ((X.D.lv h).getD i dSM) + 1) (clampLP d B (gOf ((X.D.lv h).getD i dSM) + 1)
      (nmergeStep d W V (gOf ((X.D.lv h).getD i dSM)) (Dq h i)
        (cinF d W V (icomT X.D.p U P (t / 2 ^ h - 1) h) (X.D.lv h) (πAG d w X.D st h) i)
        (cinF d W V (icomT X.D.p U P ((t + 1) / 2 ^ h - 1) h) (X.D.lv h) (πR d X h acc) i)
        (πAG d w X.D st h i) (πR d X h acc i))))

/-- The input of the first fresh step, materialized. -/
def X0s (st : List Bool) (h : ℕ) (acc : List ℤ) : List ℤ :=
  matL (2 * L0 d) (cat2 (L0 d) (ew (yLs d w X st h)) (ew (yRs X h acc)))

/-- One proof of `hcanC`, from its step and input. -/
def hstepP (sm : Step × ℕ) (Y : Vec) : LPf :=
  clampLP d B (gOf sm) (canonP d (gOf sm)
    (toLPf (hP d W V sm.1.1 (tauOf sm.1.2) sm.1.2.length sm.2 (clampV (len d (gOf sm)) Y))))

/-- The fresh part of the parent's entries. -/
def entsF (st : List Bool) (h : ℕ) (acc : List ℤ) : List ℤ :=
  (List.range (frSS X h).length).flatMap (fun j =>
    stepEnts d (gOf ((frSS X h).getD j dSM)) (hstepP d W V B ((frSS X h).getD j dSM)
      (vecOf (blk (2 * L0 d) (frFold d (2 * L0 d) (frSS X h) (X0s d w X st h acc)) j))))

/-- **The packed merge.** -/
def mergeP (st : List Bool) (t h : ℕ) (acc : List ℤ) : List ℤ :=
  ((((X.combE h (yLs d w X st h ++ yRs X h acc)).map b01) ++
    (entsM d w X W V B Dq U P st t h acc ++ entsF d w X W V B st h acc)) ++ List.replicate ℓ 0).take ℓ

end

section
variable {d : ℕ}

theorem hcanCj_eq (W V : Mat) (B : ℕ) (ss : List (Step × ℕ)) (X : Vec) (j : ℕ) :
    hcanCj d W V B ss X j = hstepP d W V B (ss.getD j dSM) (xcs d ss X j) := rfl

theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) (a : α) (b : β) (i : ℕ) (hi : i < l.length) :
    (l.map f).getD i b = f (l.getD i a) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]

theorem range_getD (n i : ℕ) (hi : i < n) : (List.range n).getD i 0 = i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_range]

theorem cinF_congr (W V C0 : Mat) (ss : List (Step × ℕ)) (f g : ℕ → LPf) (i : ℕ) (h : i ≠ 0 → f (i - 1) = g (i - 1)) :
    cinF d W V C0 ss f i = cinF d W V C0 ss g i := by
  unfold cinF; split_ifs with hi
  · rfl
  · rw [h hi]

/-- Honest chains are bounded along `xcs`. -/
theorem chainB_xcs : ∀ (ss : List (Step × ℕ)) (X : Vec), ChainB d ss X →
    ∀ j < ss.length, ∀ l < len d (gOf (ss.getD j dSM)), |xcs d ss X j l| ≤ 1
  | [], _, _, j, hj => by simp at hj
  | (s, m) :: ss, X, hc, 0, _ => fun l hl => hc.1 l hl
  | (s, m) :: ss, X, hc, j + 1, hj => by
    intro l hl
    rw [xcs_cons]
    have hX : clampV (len d (gOf (s, m))) X = X := clampV_eq _ X hc.1
    rw [hX]
    exact chainB_xcs ss _ hc.2 j (by simpa using hj) l (by simpa using hl)

theorem len_ge (hd : 0 < d) (g : ℕ) : L0 d ≤ len d g := Nat.le_mul_of_pos_right _ (Nat.one_le_two_pow)

/-- Fresh chains vanish beyond the current block. -/
theorem xcs_zero (hd : 0 < d) : ∀ (ss : List (Step × ℕ)) (X : Vec), (∀ sm ∈ ss, sm.2 = 0) →
    (∀ l, len d (gOf (ss.getD 0 dSM)) ≤ l → X l = 0) →
    ∀ j < ss.length, ∀ l, len d (gOf (ss.getD j dSM)) ≤ l → xcs d ss X j l = 0
  | [], _, _, _, j, hj => by simp at hj
  | (s, m) :: ss, X, hm, hX, 0, _ => hX
  | (s, m) :: ss, X, hm, hX, j + 1, hj => by
    intro l hl
    rw [xcs_cons]
    have hm0 : m = 0 := hm (s, m) (by simp)
    subst hm0
    refine xcs_zero hd ss _ (fun sm hsm => hm sm (by simp [hsm])) ?_ j (by simpa using hj) l (by simpa using hl)
    intro l' hl'
    exact bwS_zero hd s _ (clampV_zero _ _ _ (by simpa [gOf] using hX)) l'
      (le_trans (len_ge hd _) hl')

theorem cat2_zero (hd : 0 < d) (y0 y1 : List Bool) (h1 : y1.length < L0 d) :
    ∀ l, 2 * L0 d ≤ l → cat2 (L0 d) (ew y0) (ew y1) l = 0 := by
  intro l hl
  unfold cat2 ew
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- **The packed merge is the merge**, given the fresh-chain facts. -/
theorem mergeP_eq (hd : 0 < d) (w : ℕ) (X : CU) (W V : Mat) (B ℓ : ℕ) (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat)
    (U P : ℕ → ℕ → Mat) (st : List Bool) (t h K : ℕ) (acc : List ℤ)
    (hK0 : 2 * K = t / 2 ^ h - 1) (hK1 : 2 * K + 1 = (t + 1) / 2 ^ h - 1)
    (hlv : X.D.lv (h + 1) = (X.D.lv h).map (fun sm => (sm.1, sm.2 + 1)) ++ frSS X h)
    (hn : 1 ≤ (frSS X h).length)
    (hX0 : ∀ l, 2 * L0 d ≤ l → cat2 (L0 d) (ew (yLs d w X st h)) (ew (yRs X h acc)) l = 0)
    (hz : ∀ j < (frSS X h).length, ∀ l, 2 * L0 d ≤ l →
      xcs d (frSS X h) (cat2 (L0 d) (ew (yLs d w X st h)) (ew (yRs X h acc))) j l = 0)
    (hb : ∀ j < (frSS X h).length, ∀ l < 2 * L0 d,
      (xcs d (frSS X h) (cat2 (L0 d) (ew (yLs d w X st h)) (ew (yRs X h acc))) j l).natAbs ≤ 1) :
    mergeP d w X W V B ℓ Dq U P st t h acc =
      packNP d X ℓ (h + 1) (mergeNPT d X W V B Dq U P h K (slotNP d w X st h) (unpNP d X h acc)) := by
  set Xc := cat2 (L0 d) (ew (yLs d w X st h)) (ew (yRs X h acc)) with hXc
  have hvX0 : vecOf (X0s d w X st h acc) = Xc := vecOf_matL _ _ hX0
  have hlL : (slotNP d w X st h).πs.length = (X.D.lv h).length := by simp [slotNP]
  have hlR : (unpNP d X h acc).πs.length = (X.D.lv h).length := by simp [unpNP, nodeOf_len]
  unfold mergeP packNP mergeNPT
  congr 2
  refine congrArg₂ (· ++ ·) rfl ?_
  dsimp only
  rw [hlv, nodeEnts_append _ _ _ _ (by
    rw [mergedListQ_map W V B _ _ _ _ _ _ (chainC_len W V _ _ _ hlL) (chainC_len W V _ _ _ hlR) hlL hlR]; simp)]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · -- the merged part
    rw [mergedListQ_map W V B _ _ _ _ _ _ (chainC_len W V _ _ _ hlL) (chainC_len W V _ _ _ hlR) hlL hlR,
      nodeEnts_flatMap _ _ (by simp)]
    unfold entsM
    simp only [List.length_map]
    refine List.flatMap_congr (fun i hi => ?_)
    rw [List.mem_range] at hi
    have hL : ∀ j < (X.D.lv h).length, (slotNP d w X st h).πs.getD j dLP = πAG d w X.D st h j := by
      intro j hj
      simp only [slotNP]
      rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp
    have hR : ∀ j < (X.D.lv h).length, (unpNP d X h acc).πs.getD j dLP = πR d X h acc j := by
      intro j hj; simp only [unpNP]; rw [nodeOf_getD _ _ _ hj]; rfl
    rw [getD_map_lt _ _ dSM _ _ hi, getD_map_lt _ (List.range _) 0 _ _ (by simpa using hi), range_getD _ _ hi,
      chainC_getD W V _ _ _ hlL i hi, chainC_getD W V _ _ _ hlR i hi,
      cinF_congr W V _ _ (fun j => (slotNP d w X st h).πs.getD j dLP) (πAG d w X.D st h) i (fun h0 => hL _ (by omega)),
      cinF_congr W V _ _ (fun j => (unpNP d X h acc).πs.getD j dLP) (πR d X h acc) i (fun h0 => hR _ (by omega)),
      hL i hi, hR i hi, ← hK0, ← hK1]
    simp only [gOf, add_assoc]
  · -- the fresh part
    rw [show List.map (fun s => (s, 0)) (X.fresh h) = frSS X h from rfl, hcanC_map, nodeEnts_flatMap _ _ (by simp)]
    unfold entsF
    refine List.flatMap_congr (fun j hj => ?_)
    rw [List.mem_range] at hj
    rw [getD_map_lt _ (List.range _) 0 _ _ (by simpa using hj), range_getD _ _ hj]
    have hblk := frFold_blk (d := d) (2 * L0 d) (frSS X h) (X0s d w X st h acc) (matL_len _ _) hn
      (by rw [hvX0]; exact hz) (by rw [hvX0]; exact hb) j hj
    rw [hvX0] at hblk
    rw [hcanCj_eq, hblk]
    rfl

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_up3 -/
section

/-! # Corollary 6.16, part 62: the formula-level `Update` `updP`, and its correctness on honest states -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

section
variable (d w : ℕ) (X : CU) (W V : Mat) (B ℓ : ℕ) (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat) (U P : ℕ → ℕ → Mat)

/-- The entries of a chain of fresh proofs, from the materialized inputs. -/
def entsC (M : ℕ) (ss : List (Step × ℕ)) (X0 : List ℤ) : List ℤ :=
  (List.range ss.length).flatMap (fun j =>
    stepEnts d (gOf (ss.getD j dSM)) (hstepP d W V B (ss.getD j dSM) (vecOf (blk M (frFold d M ss X0) j))))

/-- The packed leaf proof. -/
def leafP (t : ℕ) : List ℤ :=
  (((X.leafE (bitsBE X.D.p t)).map b01 ++ entsC d W V B (2 * L0 d) (X.D.lv 0) (matL (2 * L0 d) (inp d X.D.p t 0))) ++
    List.replicate ℓ 0).take ℓ

def carryOpP (st : List Bool) (t : ℕ) (acc : List ℤ) (h : ℕ) : List ℤ :=
  if actv d w X st h then clampL ℓ B (mergeP d w X W V B ℓ Dq U P st t h acc) else acc

def carryP (st : List Bool) (t : ℕ) : List ℤ :=
  (List.range (X.D.p + 1)).foldl (carryOpP d w X W V B ℓ Dq U P st t) (clampL ℓ B (leafP d X W V B ℓ t))

/-- `slotOut` with the carry as a parameter. -/
def slotOutG (cr : List ℤ) (st : List Bool) (h : ℕ) : List Bool :=
  if h < hstar d w X st then List.replicate (slotLenG d w X.D h) false
  else if h = hstar d w X st then
    true :: ((cr.take (X.D.wid h)).map (fun v => decide (v = 1)) ++
      entsBits w ((cr.drop (X.D.wid h)).take (nodeSz d (X.D.lv h))))
  else (st.drop (offsG d w X.D h)).take (slotLenG d w X.D h)

/-- `updW` with the carry as a parameter. -/
def updG (cr : List ℤ) (st : List Bool) : List Bool :=
  if decide (st.length = ℓ) && decide (offsG d w X.D (X.D.p + 1) ≤ ℓ) && decide (decTG X.D st < 2 ^ X.D.p) then
    ((bitsBE (X.D.p + 1) (decTG X.D st + 1) ++
      (List.range (X.D.p + 1)).flatMap (slotOutG d w X cr st)) ++ List.replicate ℓ false).take ℓ
  else st

/-- **The formula-level `Update`.** -/
def updP (st : List Bool) : List Bool :=
  updG d w X ℓ (carryP d w X W V B ℓ Dq U P st (decTG X.D st)) st

end

theorem updW_G (d w : ℕ) (X : CU) (W V : Mat) (B ℓ : ℕ) (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat) (U P : ℕ → ℕ → Mat)
    (st : List Bool) :
    updW d w X W V B ℓ Dq U P st = updG d w X ℓ (carry d w X W V B ℓ Dq U P st (decTG X.D st)) st := rfl

section
variable {d : ℕ}

/-- **Chain entries from the block fold** are the entries of `hcanC`. -/
theorem entsC_eq (W V : Mat) (B M : ℕ) (ss : List (Step × ℕ)) (X0 : List ℤ) (hX0 : X0.length = M)
    (hz : ∀ j < ss.length, ∀ l, M ≤ l → xcs d ss (vecOf X0) j l = 0)
    (hb : ∀ j < ss.length, ∀ l < M, (xcs d ss (vecOf X0) j l).natAbs ≤ 1) :
    entsC d W V B M ss X0 = nodeEnts d ss (hcanC d W V B ss (vecOf X0)) := by
  rw [hcanC_map, nodeEnts_flatMap _ _ (by simp)]
  unfold entsC
  refine List.flatMap_congr (fun j hj => ?_)
  rw [List.mem_range] at hj
  rw [getD_map_lt _ (List.range _) 0 _ _ (by simpa using hj), range_getD _ _ hj, hcanCj_eq,
    frFold_blk M ss X0 hX0 (by omega) hz hb j hj]

theorem lev_a (C : RTC) (k : ℕ) : ∀ s ∈ lev d C k, s.1 ≤ 1 := by
  intro s hs
  unfold lev at hs
  split_ifs at hs
  · simp only [List.mem_map] at hs; obtain ⟨l, _, rfl⟩ := hs; simp
  · simp only [List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨l, _, rfl⟩ <;> simp

theorem getD_mem' (ss : List (Step × ℕ)) (j : ℕ) (hj : j < ss.length) : ss.getD j dSM ∈ ss := by
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _

/-- **Honest fresh chains satisfy the block-fold hypotheses.** -/
theorem chain_facts (hd : 0 < d) (ss : List (Step × ℕ)) (X : Vec) (hm : ∀ sm ∈ ss, sm.2 = 0)
    (ha : ∀ sm ∈ ss, sm.1.1 ≤ 1) (hc : ChainB d ss X) (hX : ∀ l, len d (gOf (ss.getD 0 dSM)) ≤ l → X l = 0) :
    (∀ j < ss.length, ∀ l, 2 * L0 d ≤ l → xcs d ss X j l = 0) ∧
    (∀ j < ss.length, ∀ l < 2 * L0 d, (xcs d ss X j l).natAbs ≤ 1) := by
  have hlen : ∀ j < ss.length, len d (gOf (ss.getD j dSM)) ≤ 2 * L0 d := by
    intro j hj
    have h1 := ha _ (getD_mem' ss j hj)
    have h2 := hm _ (getD_mem' ss j hj)
    unfold gOf len
    rw [h2, add_zero]
    calc L0 d * 2 ^ (ss.getD j dSM).1.1 ≤ L0 d * 2 ^ 1 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h1)
      _ = 2 * L0 d := by ring
  have hz := xcs_zero hd ss X hm hX
  refine ⟨fun j hj l hl => hz j hj l (le_trans (hlen j hj) hl), fun j hj l hl => ?_⟩
  by_cases hl' : l < len d (gOf (ss.getD j dSM))
  · have := chainB_xcs ss X hc j hj l hl'
    have h2 : ((xcs d ss X j l).natAbs : ℤ) ≤ 1 := by rw [Int.natCast_natAbs]; exact this
    exact_mod_cast h2
  · rw [hz j hj l (by omega)]; simp

/-- The honest fresh chain of the parent `(h + 1, K)` (extracted from `mergeNPC_honest`). -/
theorem fresh_chainB (hd : 0 < d) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V)
    (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (h K : ℕ) (hh : h + 1 ≤ C.p) :
    ChainB d ((lev d C (h + 1)).map (fun s => (s, 0)))
      (cat2 (L0 d) (ew (C.nodeVal h (bitsBE (C.p - h) (2 * K)))) (ew (C.nodeVal h (bitsBE (C.p - h) (2 * K + 1))))) := by
  obtain ⟨_, p2⟩ := nm_parts hd W V hWs hVs C hC hL h K hh
  have hcons : ConsTo 1 ((lev d C (h + 1)).map (fun s => (s, 0))) 0 := by
    have hlev : lev d C (h + 1) = (1, firstLayer (L0 d) (C.width h)) :: (circLayers (C.combAt (h + 1))).map (fun l => (0, l)) := by
      simp [lev]
    rw [hlev, List.map_cons, List.map_map]
    exact ⟨rfl, by simpa [Function.comp_def] using consTo_zero 0 (circLayers (C.combAt (h + 1)))⟩
  obtain ⟨-, ok1⟩ := consTo_levsM hd C hC hL (h + 1) K hh
  have hsplit : ∀ s ∈ (lev d C (h + 1)).map (fun s => (s, 0)), StepOK d s.1 := by
    intro s hs; rw [levsM_succ] at ok1; exact ok1 s (List.mem_append_right _ hs)
  obtain ⟨cb, hag⟩ := p2 _ (fun l _ => rfl)
  exact chainB_congr hd _ 1 _ _ hcons hsplit hag cb

theorem levsM_zero_facts (C : RTC) : ∀ sm ∈ levsM d C 0, sm.2 = 0 ∧ sm.1.1 ≤ 1 := by
  intro sm hsm
  simp only [levsM, zero_add, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hsm
  obtain ⟨s, hs, rfl⟩ := hsm
  exact ⟨rfl, lev_a C 0 s hs⟩

theorem inp_zero (p K h : ℕ) : ∀ l, len d h ≤ l → inp d p K h l = 0 := by
  intro l hl; unfold inp; rw [if_neg (by omega)]

variable {w : ℕ} (hd : 0 < d) (hw : 1 ≤ w) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V) (hW : Bin W) (hV : Bin V)
  (B ℓ : ℕ) (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B)

include hd hC hL in
/-- **The packed leaf** is the packed honest leaf proof. -/
theorem leafP_eq (t : ℕ) : leafP d (cuOf d C) W V B ℓ t = packNP d (cuOf d C) ℓ 0 (leafNPT d (cuOf d C) W V B t) := by
  obtain ⟨-, -, b1⟩ := node_chain hd C hC hL 0 t (Nat.zero_le _) 0 le_rfl
  change ChainB d (levsM d C 0) _ at b1
  have hz0 : ∀ l, len d (gOf ((levsM d C 0).getD 0 dSM)) ≤ l → inp d C.p t 0 l = 0 := by
    intro l hl
    exact inp_zero C.p t 0 l (le_trans (by unfold len; simp) (le_trans (len_ge hd _) hl))
  obtain ⟨hz, hb⟩ := chain_facts hd (levsM d C 0) (inp d C.p t 0) (fun sm h => (levsM_zero_facts C sm h).1)
    (fun sm h => (levsM_zero_facts C sm h).2) b1 hz0
  have hv : vecOf (matL (2 * L0 d) (inp d C.p t 0)) = inp d C.p t 0 :=
    vecOf_matL _ _ (fun l hl => inp_zero C.p t 0 l (le_trans (by unfold len; simp; omega) hl))
  unfold leafP packNP leafNPT
  simp only [cuOf, cdOf]
  rw [entsC_eq W V B _ _ _ (matL_len _ _) (by rw [hv]; exact hz) (by rw [hv]; exact hb), hv]

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_up4 -/
section

/-! # Corollary 6.16, part 63: **the formula-level `Update` is correct on honest states** -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

section
variable {d w : ℕ} {C : RTC}
variable (hd : 0 < d) (hw : 1 ≤ w) (W V : Mat) (hWs : Sup d (mC d) W) (hVs : Sup d (mC d) V) (hW : Bin W) (hV : Bin V)
  (B ℓ : ℕ) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) (hB : (Sz d (L0 d + 4) ^ 9) ^ (3 * C.p + 1) ≤ B)
  (hBw : B < 2 ^ (w - 1)) (hℓ : offs d w C (C.p + 1) ≤ ℓ) (t : ℕ) (ht : t < 2 ^ C.p)

include hd hw hWs hVs hW hV hC hL hB hBw hℓ ht in
/-- **The formula-level carry on an honest state.** -/
theorem carryP_honest (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat) (U P : ℕ → ℕ → Mat)
    (hD : ∀ h ≤ C.p, ∀ i < (levsM d C h).length, Box3 d (Dq h i) (digests d C W V h i))
    (hU : ∀ h ≤ C.p, ∀ c ≤ C.p, Box2 d (U h c) (cU d W h c) ∧ Box2 d (P h c) (cP d W C.p h c)) :
    carryP d w (cuOf d C) W V B ℓ Dq U P (encS d w C ℓ t (slotsH d W V C t)) t =
      packNP d (cuOf d C) ℓ (fz C.p t) (hnode d W V C (fz C.p t) ((t + 1) / 2 ^ fz C.p t - 1)) := by
  set st := encS d w C ℓ t (slotsH d W V C t) with hst
  have hS := good_honest (w := w) hd W V hWs hVs hW hV B hC hL hB hBw t ht.le
  obtain ⟨hfz, hb, _⟩ := fz_spec C.p t ht
  obtain ⟨hdv, -, -, -⟩ := fz_facts C.p t ht
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (Sz_facts hd _).2.2.2.2.2)) hB
  have hgood := fun h hh K => hnode_good (h := h) (K := K) hd W V hWs hVs hW hV B C hC hL hB hh
  have hpL : C.size < L0 d := by omega
  set f := carryOpP d w (cuOf d C) W V B ℓ Dq U P st t with hf
  set a0 := clampL ℓ B (leafP d (cuOf d C) W V B ℓ t) with ha0
  have hlow : ∀ n, n ≤ fz C.p t → (List.range n).foldl f a0 =
      packNP d (cuOf d C) ℓ n (hnode d W V C n ((t + 1) / 2 ^ n - 1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [List.range_zero, List.foldl_nil, ha0, leafP_eq hd W V B ℓ C hC hL t, leafNPT_eq,
        leafNPC_honest hd W V hWs hVs hW hV B C hC hL hB t]
      simp only [pow_zero, Nat.div_one, Nat.add_sub_cancel]
      exact clamp_pack _ ℓ B 0 _ hB1 (hgood 0 (Nat.zero_le _) t).2.2
    | succ n ih =>
      intro hn
      have hnp : n ≤ C.p := by omega
      have hn1 : n + 1 ≤ C.p := by omega
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil, hf]
      unfold carryOpP
      rw [actv_honest hd W V hWs hVs hW hV B ℓ hC hL hB hBw t ht n hnp, if_pos (decide_eq_true (by omega))]
      have hbn := hb n (by omega)
      obtain ⟨-, -, d3, d4⟩ := (inc_facts t n (hdv n (by omega))).1 hbn
      obtain ⟨gy, gc, _⟩ := hgood n hnp ((t + 1) / 2 ^ n - 1)
      set K := (t + 1) / 2 ^ (n + 1) - 1 with hK
      set acc := packNP d (cuOf d C) ℓ n (hnode d W V C n ((t + 1) / 2 ^ n - 1)) with hacc
      have hfit := slot_fits hw ℓ hℓ n hnp
      have hunp : unpNP d (cuOf d C) n acc = hnode d W V C n ((t + 1) / 2 ^ n - 1) :=
        unp_pack hd (cuOf d C) ℓ n _ gy gc hfit
      have hsl := slotNP_honest hd hw ℓ t W V hS n hnp hbn
      -- the input of the fresh chain
      have hyL : yLs d w (cuOf d C) st n = C.nodeVal n (bitsBE (C.p - n) (2 * K)) := by
        change (slotNP d w (cuOf d C) st n).y = _
        rw [hsl, d3]; rfl
      have hyR : yRs (cuOf d C) n acc = C.nodeVal n (bitsBE (C.p - n) (2 * K + 1)) := by
        change (unpNP d (cuOf d C) n acc).y = _
        rw [hunp, d4]; rfl
      have hlenR : (C.nodeVal n (bitsBE (C.p - n) (2 * K + 1))).length < L0 d := by
        have h1 : (C.nodeVal n (bitsBE (C.p - n) (2 * K + 1))).length = C.width n := (hgood n hnp (2 * K + 1)).1
        have := width_le C hC n hnp
        omega
      have hX0 := cat2_zero hd (C.nodeVal n (bitsBE (C.p - n) (2 * K))) _ hlenR
      have hfr : frSS (cuOf d C) n = (lev d C (n + 1)).map (fun s => (s, 0)) := rfl
      have hfr0 : gOf ((frSS (cuOf d C) n).getD 0 dSM) = 1 := by
        rw [hfr]; simp [lev, gOf]
      obtain ⟨hz, hbb⟩ := chain_facts hd (frSS (cuOf d C) n) _
        (by rw [hfr]; intro sm hsm; simp only [List.mem_map] at hsm; obtain ⟨s, _, rfl⟩ := hsm; rfl)
        (by rw [hfr]; intro sm hsm; simp only [List.mem_map] at hsm; obtain ⟨s, hs, rfl⟩ := hsm; exact lev_a C _ s hs)
        (by rw [hfr]; exact fresh_chainB hd W V hWs hVs C hC hL n K hn1)
        (by rw [hfr0]; intro l hl; exact hX0 l (by unfold len at hl; simpa [mul_comm] using hl))
      have hlv : (cuOf d C).D.lv (n + 1) = ((cuOf d C).D.lv n).map (fun sm => (sm.1, sm.2 + 1)) ++ frSS (cuOf d C) n :=
        levsM_succ C n
      have hnf : 1 ≤ (frSS (cuOf d C) n).length := by rw [hfr]; simp [lev]
      rw [mergeP_eq hd w (cuOf d C) W V B ℓ Dq U P st t n K acc d3 d4 hlv hnf
          (by rw [hyL, hyR]; exact hX0) (by rw [hyL, hyR]; exact hz) (by rw [hyL, hyR]; exact hbb),
        hsl, hunp, mergeNPT_eq hd W V B C Dq U P n _ hnp (hD n hnp) (hU n hnp), ← d3, ← d4,
        mergeNPC_honest hd W V hWs hVs hW hV B C hC hL hB n _ hn1]
      exact clamp_pack _ ℓ B (n + 1) _ hB1 (hgood (n + 1) hn1 _).2.2
  have hhigh : ∀ k, fz C.p t + k ≤ C.p + 1 → (List.range (fz C.p t + k)).foldl f a0 =
      packNP d (cuOf d C) ℓ (fz C.p t) (hnode d W V C (fz C.p t) ((t + 1) / 2 ^ fz C.p t - 1)) := by
    intro k
    induction k with
    | zero => intro _; exact hlow _ le_rfl
    | succ k ih =>
      intro hk
      rw [← add_assoc, List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil, hf]
      unfold carryOpP
      rw [actv_honest hd W V hWs hVs hW hV B ℓ hC hL hB hBw t ht _ (by omega), if_neg (by simp)]
  unfold carryP
  have := hhigh (C.p + 1 - fz C.p t) (by omega)
  rwa [show fz C.p t + (C.p + 1 - fz C.p t) = C.p + 1 by omega] at this

include hd hw hWs hVs hW hV hC hL hB hBw hℓ ht in
/-- **The formula-level `Update` maps the honest state at `t` to the honest state at `t + 1`.** -/
theorem updP_honest (Dq : ℕ → ℕ → ℕ → ℕ → ℕ → Mat) (U P : ℕ → ℕ → Mat)
    (hD : ∀ h ≤ C.p, ∀ i < (levsM d C h).length, Box3 d (Dq h i) (digests d C W V h i))
    (hU : ∀ h ≤ C.p, ∀ c ≤ C.p, Box2 d (U h c) (cU d W h c) ∧ Box2 d (P h c) (cP d W C.p h c)) :
    updP d w (cuOf d C) W V B ℓ Dq U P (encS d w C ℓ t (slotsH d W V C t)) =
      encS d w C ℓ (t + 1) (slotsH d W V C (t + 1)) := by
  have hT : decTG (cuOf d C).D (encS d w C ℓ t (slotsH d W V C t)) = t :=
    decT_encS ℓ t _ (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hc := (carryP_honest hd hw W V hWs hVs hW hV B ℓ hC hL hB hBw hℓ t ht Dq U P hD hU).trans
    (carry_honest hd hw W V hWs hVs hW hV B ℓ hC hL hB hBw hℓ t ht Dq U P hD hU).symm
  have hw' := updW_honest hd hw W V hWs hVs hW hV B ℓ hC hL hB hBw hℓ t ht Dq U P hD hU
  rw [updW_G, hT] at hw'
  unfold updP
  rw [hT, hc]
  exact hw'

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_uq1 -/
section

/-! # Corollary 6.16, part 64: polynomial time — generic pieces of `updP`

Entrywise polynomial-time `vecOf`, `clampV`, `bwS` (for steps with `a ≤ 1`), the `stepOf` reader,
`canonP`, `clampLP` and `stepEnts`. -/

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Parse

section
variable {α : Type} [Coding α] [Inhabited α]

theorem pv_vecOf {xs : α → List ℤ} (hx : Poly xs) : PV (fun z => vecOf (xs z)) := by
  unfold PV vecOf; exact lgetD_c 0 (Poly.comp hx Poly.fst) Poly.snd

/-- `clampV` is entrywise polynomial-time (for a range bounded by a witness). -/
theorem pv_clampV {n : α → ℕ} (hn : Poly n) {X : α → Vec} (hX : PV X) {Wt : α → List Unit} (hW : Poly Wt)
    (hb : ∀ z, n z ≤ (Wt z).length) : PV (fun z => clampV (n z) (X z)) := by
  unfold PV clampV
  have hall : Poly (fun z => (List.range (n z)).all (fun l => decide ((X z l).natAbs ≤ 1))) :=
    all_range_c (p := fun y : α × ℕ => decide ((X y.1 y.2).natAbs ≤ 1))
      (Poly.nat_le_comp (inatAbs_c hX) (const_c 1)) hn hW hb
  have e : (fun y : α × ℕ => (if (List.range (n y.1)).all (fun l => decide ((X y.1 l).natAbs ≤ 1)) then X y.1 else 0) y.2) =
      fun y => if (List.range (n y.1)).all (fun l => decide ((X y.1 l).natAbs ≤ 1)) = true then X y.1 y.2 else 0 := by
    funext y; split_ifs <;> rfl
  rw [e]
  exact Poly.ite_prop (eqtrue_c (Poly.comp hall Poly.fst)) hX (const_c 0)

/-- `len d a` for `a ≤ 1`. -/
theorem lenD_c {dd a : α → ℕ} (hdd : Poly dd) (ha : Poly a) (ha1 : ∀ z, a z ≤ 1) :
    Poly (fun z => len (dd z) (a z)) := by
  have e : (fun z => len (dd z) (a z)) = fun z => L0 (dd z) * (if a z = 0 then 1 else 2) := by
    funext z; unfold len
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (ha1 z) with h | h <;> simp [h]
  rw [e]
  exact mul_c (L0_c hdd hdd hdd) (Poly.ite_prop (Poly.nat_eq_comp ha (const_c 0)) (const_c 1) (const_c 2))

/-- **`bwS` is entrywise polynomial-time** for steps with `a ≤ 1`. -/
theorem pv_bwS {dd : α → ℕ} (hdd : Poly dd) {s : α → Step} (hs : Poly s) (ha1 : ∀ z, (s z).1 ≤ 1)
    {X : α → Vec} (hX : PV X) : PV (fun z => bwS (dd z) (s z) (X z)) := by
  unfold PV
  have e : (fun y : α × ℕ => bwS (dd y.1) (s y.1) (X y.1) y.2) = fun y =>
      ∑ k ∈ range (s y.1).2.length,
        ((tauOf (s y.1).2 k).2.2.2 * X y.1 (y.2 / L0 (dd y.1) * len (dd y.1) (s y.1).1 + (tauOf (s y.1).2 k).1) *
          X y.1 (y.2 / L0 (dd y.1) * len (dd y.1) (s y.1).1 + (tauOf (s y.1).2 k).2.1)) *
          (if y.2 % L0 (dd y.1) = (tauOf (s y.1).2 k).2.2.1 then 1 else 0) := by
    funext y
    simp only [bwS, bw, lout, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vsh, unit]
  rw [e]
  have hts : Poly (fun z => (s z).2) := Poly.comp (f := fun x : Step => x.2) (g := s) Poly.snd hs
  have hz : Poly (fun w : (α × ℕ) × ℕ => w.1.1) := Poly.comp Poly.fst Poly.fst
  have hl : Poly (fun w : (α × ℕ) × ℕ => w.1.2) := Poly.comp Poly.snd Poly.fst
  have hd' := Poly.comp hdd hz
  have hs' : Poly (fun w : (α × ℕ) × ℕ => s w.1.1) := Poly.comp hs hz
  have hτ : Poly (fun w : (α × ℕ) × ℕ => tauOf (s w.1.1).2 w.2) := poly_tau (Poly.comp Poly.snd hs') Poly.snd
  have hsh : Poly (fun w : (α × ℕ) × ℕ => w.1.2 / L0 (dd w.1.1) * len (dd w.1.1) (s w.1.1).1) :=
    mul_c (div_c hl (L0_c hd' hd' hd')) (lenD_c hd' (Poly.comp Poly.fst hs') (fun w => ha1 w.1.1))
  have hXa : ∀ {o : (α × ℕ) × ℕ → ℕ}, Poly o → Poly (fun w : (α × ℕ) × ℕ => X w.1.1 (o w)) :=
    fun ho => pv_app hX hz ho
  refine sum_range_c (f := fun w : (α × ℕ) × ℕ =>
      ((tauOf (s w.1.1).2 w.2).2.2.2 * X w.1.1 (w.1.2 / L0 (dd w.1.1) * len (dd w.1.1) (s w.1.1).1 + (tauOf (s w.1.1).2 w.2).1) *
        X w.1.1 (w.1.2 / L0 (dd w.1.1) * len (dd w.1.1) (s w.1.1).1 + (tauOf (s w.1.1).2 w.2).2.1)) *
        (if w.1.2 % L0 (dd w.1.1) = (tauOf (s w.1.1).2 w.2).2.2.1 then 1 else 0))
    ?_ (len_c (Poly.comp (f := fun z => (s z).2) (g := (Prod.fst : α × ℕ → α)) hts Poly.fst)) (witK1 hts)
    (fun y => by simp)
  refine imul_c (imul_c (imul_c (Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd hτ)))
    (hXa (add_c hsh (Poly.comp Poly.fst hτ)))) (hXa (add_c hsh (Poly.comp Poly.fst (Poly.comp Poly.snd hτ))))) ?_
  exact Poly.ite_prop (Poly.nat_eq_comp (mod_c hl (L0_c hd' hd' hd'))
    (Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.snd hτ)))) (const_c 1) (const_c 0)

/-- **The `stepOf` reader is polynomial-time.** -/
theorem pt_stepOf {dd g : α → ℕ} (hdd : Poly dd) (hg : Poly g) {E : α → List ℤ} (hE : Poly E) :
    PT3 (fun z => (stepOf (dd z) (g z) (E z)).T) ∧ PT1 (fun z => (stepOf (dd z) (g z) (E z)).L) := by
  constructor
  · unfold PT3 PM stepOf
    have hz : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.1) := Poly.comp Poly.fst Poly.fst
    have hd : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => dd y.1.1) := Poly.comp hdd hz
    have hr : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.2.1) := Poly.comp Poly.fst (Poly.comp Poly.snd Poly.fst)
    have hμ : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.2.2.1) :=
      Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst))
    have hν : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.2.2.2) :=
      Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst))
    have hρ : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.2.1) := Poly.comp Poly.fst Poly.snd
    have hj : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.2.2) := Poly.comp Poly.snd Poly.snd
    have hR := rowsG_c hd (Poly.comp hg hz)
    exact Poly.ite_prop (and_c (Poly.nat_lt_comp hr (mul_c hd hd)) (and_c (Poly.nat_lt_comp hμ hd)
      (and_c (Poly.nat_lt_comp hν hd) (and_c (Poly.nat_lt_comp hρ hR) (Poly.nat_lt_comp hj hd)))))
      (lgetD_c 0 (Poly.comp hE hz) (add_c (mul_c (add_c (mul_c (add_c (mul_c (add_c (mul_c hr hd) hμ) hd) hν) hR) hρ) hd) hj))
      (const_c 0)
  · unfold PT1 PM stepOf
    have hz : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.1.1) := Poly.comp Poly.fst Poly.fst
    have hd : Poly (fun y : (α × ℕ) × ℕ × ℕ => dd y.1.1) := Poly.comp hdd hz
    have hr : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.1.2) := Poly.comp Poly.snd Poly.fst
    have hρ : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.2.1) := Poly.comp Poly.fst Poly.snd
    have hj : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.2.2) := Poly.comp Poly.snd Poly.snd
    have hR := rowsG_c hd (Poly.comp hg hz)
    have hnT : Poly (fun y : (α × ℕ) × ℕ × ℕ => nT (dd y.1.1) (g y.1.1)) := by
      unfold nT; exact mul_c (mul_c (mul_c (mul_c (mul_c hd hd) hd) hd) hR) hd
    exact Poly.ite_prop (and_c (Poly.nat_lt_comp hr (mul_c hd hd)) (and_c (Poly.nat_lt_comp hρ hR) (Poly.nat_lt_comp hj hd)))
      (lgetD_c 0 (Poly.comp hE hz) (add_c (add_c hnT (mul_c (add_c (mul_c hr hR) hρ) hd)) hj)) (const_c 0)

/-- `canonP` is polynomial-time. -/
theorem pt_canonP {dd g : α → ℕ} (hdd : Poly dd) (hg : Poly g) {π : α → LPf}
    (hT : PT3 (fun z => (π z).T)) (hL : PT1 (fun z => (π z).L)) :
    PT3 (fun z => (canonP (dd z) (g z) (π z)).T) ∧ PT1 (fun z => (canonP (dd z) (g z) (π z)).L) := by
  constructor
  · unfold PT3 PM canonP
    have hz : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.1) := Poly.comp Poly.fst Poly.fst
    have hd : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => dd y.1.1) := Poly.comp hdd hz
    have hr : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.2.1) := Poly.comp Poly.fst (Poly.comp Poly.snd Poly.fst)
    have hμ : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.2.2.1) :=
      Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst))
    have hν : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.2.2.2) :=
      Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst))
    have hρ : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.2.1) := Poly.comp Poly.fst Poly.snd
    have hj : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.2.2) := Poly.comp Poly.snd Poly.snd
    have hR : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => (g y.1.1 + 1) * lB (dd y.1.1)) := by
      unfold lB; exact mul_c (add_c (Poly.comp hg hz) (const_c 1)) (mul_c (L0_c hd hd hd) (mC_c hd hd hd))
    exact Poly.ite_prop (and_c (Poly.nat_lt_comp hr (mul_c hd hd)) (and_c (Poly.nat_lt_comp hμ hd)
      (and_c (Poly.nat_lt_comp hν hd) (and_c (Poly.nat_lt_comp hρ hR) (Poly.nat_lt_comp hj hd))))) hT (const_c 0)
  · unfold PT1 PM canonP
    have hz : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.1.1) := Poly.comp Poly.fst Poly.fst
    have hd : Poly (fun y : (α × ℕ) × ℕ × ℕ => dd y.1.1) := Poly.comp hdd hz
    have hr : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.1.2) := Poly.comp Poly.snd Poly.fst
    have hρ : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.2.1) := Poly.comp Poly.fst Poly.snd
    have hj : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.2.2) := Poly.comp Poly.snd Poly.snd
    have hR : Poly (fun y : (α × ℕ) × ℕ × ℕ => (g y.1.1 + 1) * lB (dd y.1.1)) := by
      unfold lB; exact mul_c (add_c (Poly.comp hg hz) (const_c 1)) (mul_c (L0_c hd hd hd) (mC_c hd hd hd))
    exact Poly.ite_prop (and_c (Poly.nat_lt_comp hr (mul_c hd hd)) (and_c (Poly.nat_lt_comp hρ hR)
      (Poly.nat_lt_comp hj hd))) hL (const_c 0)

/-- `clampLP` is polynomial-time. -/
theorem pt_clampLP {dd B g : α → ℕ} (hdd : Poly dd) (hB : Poly B) (hg : Poly g) {π : α → LPf}
    (hT : PT3 (fun z => (π z).T)) (hL : PT1 (fun z => (π z).L)) {Wt : α → List Unit} (hW : Poly Wt)
    (hgd : ∀ z, g z ≤ dd z) (hWb : ∀ z, (dd z + 2) ^ 13 ≤ (Wt z).length) :
    PT3 (fun z => (clampLP (dd z) (B z) (g z) (π z)).T) ∧ PT1 (fun z => (clampLP (dd z) (B z) (g z) (π z)).L) := by
  have hv := poly_validB hdd hB hg hT hL hW hgd hWb
  have e1 : ∀ z, clampLP (dd z) (B z) (g z) (π z) =
      ⟨fun r μ ν i j => if validB (dd z) (B z) (g z) (π z) = true then (π z).T r μ ν i j else 0,
       fun r i j => if validB (dd z) (B z) (g z) (π z) = true then (π z).L r i j else 0⟩ := by
    intro z; unfold clampLP zeroLP; split_ifs <;> rfl
  simp only [e1]
  constructor
  · unfold PT3 PM
    exact Poly.ite_prop (eqtrue_c (Poly.comp hv (Poly.comp Poly.fst Poly.fst))) hT (const_c 0)
  · unfold PT1 PM
    exact Poly.ite_prop (eqtrue_c (Poly.comp hv (Poly.comp Poly.fst Poly.fst))) hL (const_c 0)

/-- **`stepEnts` is polynomial-time.** -/
theorem poly_stepEnts {dd g : α → ℕ} (hdd : Poly dd) (hg : Poly g) {π : α → LPf}
    (hT : PT3 (fun z => (π z).T)) (hL : PT1 (fun z => (π z).L)) {Wt : α → List Unit} (hW : Poly Wt)
    (hgd : ∀ z, g z ≤ dd z) (hWb : ∀ z, (dd z + 2) ^ 13 ≤ (Wt z).length) :
    Poly (fun z => stepEnts (dd z) (g z) (π z)) := by
  unfold stepEnts
  have hd : Poly (fun y : α × ℕ => dd y.1) := Poly.comp hdd Poly.fst
  have hR : Poly (fun y : α × ℕ => rowsG (dd y.1) (g y.1)) := rowsG_c hd (Poly.comp hg Poly.fst)
  have hk : Poly (fun y : α × ℕ => y.2) := Poly.snd
  have hnT : Poly (fun z => nT (dd z) (g z)) := by
    unfold nT; exact mul_c (mul_c (mul_c (mul_c (mul_c hdd hdd) hdd) hdd) (rowsG_c hdd hg)) hdd
  have hnL : Poly (fun z => nLc (dd z) (g z)) := by
    unfold nLc; exact mul_c (mul_c (mul_c hdd hdd) (rowsG_c hdd hg)) hdd
  refine app_c (Poly.list_map ?_ (range_bd_c hnT hW (fun z => (nT_le _ _ (hgd z)).trans (hWb z))))
    (Poly.list_map ?_ (range_bd_c hnL hW (fun z => (nLc_le _ _ (hgd z)).trans (hWb z))))
  · have hq := div_c (div_c hk hd) hR
    exact Poly.comp hT (Poly.pair (Poly.pair Poly.fst (Poly.pair (div_c (div_c hq hd) hd) (Poly.pair (mod_c (div_c hq hd) hd)
      (mod_c hq hd)))) (Poly.pair (mod_c (div_c hk hd) hR) (mod_c hk hd)))
  · exact Poly.comp hL (Poly.pair (Poly.pair Poly.fst (div_c (div_c hk hd) hR)) (Poly.pair (mod_c (div_c hk hd) hR) (mod_c hk hd)))

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_uq2 -/
section

/-! # Corollary 6.16, part 65: polynomial time — the merged entries `entsM` -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

section
variable (a b : ℕ) (crs pp st : List Bool) (t h : ℕ) (acc : List ℤ)

/-- The clamped reader of the packed carry. -/
def πRZ (i : ℕ) : LPf :=
  stepOf (dC a b crs) (gOf ((ssZ a b crs pp h).getD i dSM))
    (((acc.drop (widthR (rrC crs pp) h)).drop (preSz (dC a b crs) (ssZ a b crs pp h) i)).take
      (stepSz (dC a b crs) (gOf ((ssZ a b crs pp h).getD i dSM))))

/-- One merged step, clamped context. -/
def mStepZ (i : ℕ) : List ℤ :=
  stepEnts (dC a b crs) (gOf ((ssZ a b crs pp h).getD i dSM) + 1)
    (clampLP (dC a b crs) (BC a b crs) (gOf ((ssZ a b crs pp h).getD i dSM) + 1)
      (nmergeStep (dC a b crs) (crsW a b crs) (crsV a b crs) (gOf ((ssZ a b crs pp h).getD i dSM)) (QZ a b crs pp h i)
        (cinF (dC a b crs) (crsW a b crs) (crsV a b crs) (C0Z a b crs pp t h) (ssZ a b crs pp h) (πZ a b crs pp st h) i)
        (cinF (dC a b crs) (crsW a b crs) (crsV a b crs) (C0Z a b crs pp (t + 1) h) (ssZ a b crs pp h)
          (πRZ a b crs pp h acc) i)
        (πZ a b crs pp st h i) (πRZ a b crs pp h acc i)))

def entsMZ : List ℤ := (List.range (ssZ a b crs pp h).length).flatMap (mStepZ a b crs pp st t h acc)

end

/-- The update data from `(crs, pp)`. -/
def XZ (a b : ℕ) (crs pp : List Bool) : CU := cuR (dC a b crs) (rrC crs pp)

theorem πAG_eq (d w : ℕ) (rr : RR) (st : List Bool) (h : ℕ) (hh : h ≤ rr.1) :
    πAG d w (cdR d rr) st h = πAC d w rr st h := by
  funext i
  unfold πAC πAG stepOffC stepOffG
  rw [offsG_eq d w rr _ (by omega), lvC_eq d rr h hh]
  rfl

/-- **The merged entries in the clamped context.** -/
theorem entsM_eq (a b : ℕ) (crs pp st : List Bool) (t h : ℕ) (acc : List ℤ) (hh : h ≤ (rrC crs pp).1) :
    entsM (dC a b crs) (wC a b crs) (XZ a b crs pp) (crsW a b crs) (crsV a b crs) (BC a b crs)
      (QZ a b crs pp) (CuB (dC a b crs) (wC a b crs) (DC a b crs pp) 0 (ppB pp))
      (CuB (dC a b crs) (wC a b crs) (DC a b crs pp) 1 (ppB pp)) st t h acc =
    entsMZ a b crs pp st t h acc := by
  have hlv : (XZ a b crs pp).D.lv h = ssZ a b crs pp h := (lvC_eq _ _ h hh).symm
  have hπ : πAG (dC a b crs) (wC a b crs) (XZ a b crs pp).D st h = πZ a b crs pp st h := πAG_eq _ _ _ st h hh
  have hR : πR (dC a b crs) (XZ a b crs pp) h acc = πRZ a b crs pp h acc := by
    funext i; unfold πR πRZ; rw [hlv]; rfl
  unfold entsM entsMZ mStepZ
  rw [hlv, hπ, hR]
  rfl

end PPADSIS.SubexpSIS.U6

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Parse

theorem g1_le (a b : ℕ) (hb : 1 ≤ b) (crs pp : List Bool) (h i : ℕ) :
    gOf ((ssZ a b crs pp h).getD i dSM) + 1 ≤ dC a b crs := by
  have h1 := lvC_g (dC a b crs) (rrC crs pp) h i
  have h2 := rrC_p crs pp
  have h3 := lam_le_d a b hb crs
  have := min_le_right h (rrC crs pp).1
  unfold ssZ; unfold dC at h3 ⊢; unfold dC at h1
  omega

section
variable (a b : ℕ) (hb : 1 ≤ b) {α : Type} [Coding α] [Inhabited α] {crs pp st : α → List Bool} (hc : Poly crs)
  (hp : Poly pp) (hs : Poly st) {t h : α → ℕ} (ht : Poly t) (hh : Poly h)
  (hhp : ∀ z, h z ≤ (rrC (crs z) (pp z)).1)
include hb hc hp hs ht hh hhp

/-- Chain commitments for any polynomial-time family of stored proofs. -/
theorem pm_cinG {i : α → ℕ} (hi : Poly i) {πf : α → ℕ → LPf} (hLi : PT1 (fun z => (πf z (i z - 1)).L)) {C0 : α → Mat}
    (h0 : PM C0) :
    PM (fun z => cinF (dC a b (crs z)) (crsW a b (crs z)) (crsV a b (crs z)) (C0 z) (ssZ a b (crs z) (pp z) (h z))
      (πf z) (i z)) := by
  have hS : SzOK (fun z => dC a b (crs z)) (fun z => witE a b 8 (crs z)) :=
    ⟨dC_c a b hc, witE_c a b 8 hc, fun z => witE_len a b 8 (crs z)⟩
  have hi1 : Poly (fun z => i z - 1) := sub_c hi (const_c 1)
  have hD := poly_derY hS (pm_crsW a b hc) (pm_crsV a b hc) hLi (gZ_c a b hb hc hp hh hi1)
    (fun z => gZ_le a b hb hc hp hs ht hh hhp (i := fun z => i z - 1) z) (fun z => dC_pos a b hb (crs z))
    (fun z => crsM_sup 0 (crs z))
  have hU := pm_unvec (dC_c a b hc) hD
  unfold cinF PM
  simp only [ite_apply]
  exact Poly.ite_prop (Poly.nat_eq_comp (Poly.comp hi pm_z) (const_c 0)) h0 hU

variable {acc : α → List ℤ} (hacc : Poly acc)
include hacc

/-- The carry reader is polynomial-time. -/
theorem pt_πRZ {i : α → ℕ} (hi : Poly i) :
    PT3 (fun z => (πRZ a b (crs z) (pp z) (h z) (acc z) (i z)).T) ∧
    PT1 (fun z => (πRZ a b (crs z) (pp z) (h z) (acc z) (i z)).L) := by
  unfold πRZ
  have hg := gZ_c a b hb hc hp hh hi
  have hss := lvZ_c a b hb hc hp hh
  exact pt_stepOf (dC_c a b hc) hg (take_c (drop_c (drop_c hacc (poly_widthR (rrC_c hc hp) hh))
    (preSz_c _ (dC_c a b hc) hss hi)) (stepSz_c (lam_c hc) (N_c hc) (dC_c a b hc) hg))

set_option maxHeartbeats 1000000 in
/-- **One merged step is polynomial-time.** -/
theorem poly_mStepZ {i : α → ℕ} (hi : Poly i) :
    Poly (fun z => mStepZ a b (crs z) (pp z) (st z) (t z) (h z) (acc z) (i z)) := by
  unfold mStepZ nmergeStep
  have hS : SzOK (fun z => dC a b (crs z)) (fun z => witE a b 8 (crs z)) :=
    ⟨dC_c a b hc, witE_c a b 8 hc, fun z => witE_len a b 8 (crs z)⟩
  have hW := pm_crsW a b hc
  have hV := pm_crsV a b hc
  have hd := dC_c a b hc
  have hg := gZ_c a b hb hc hp hh hi
  have hg1 : Poly (fun z => gOf ((ssZ a b (crs z) (pp z) (h z)).getD (i z) dSM) + 1) := add_c hg (const_c 1)
  have hgd : ∀ z, gOf ((ssZ a b (crs z) (pp z) (h z)).getD (i z) dSM) ≤ dC a b (crs z) :=
    fun z => gZ_le a b hb hc hp hs ht hh hhp (i := i) z
  have hg1d : ∀ z, gOf ((ssZ a b (crs z) (pp z) (h z)).getD (i z) dSM) + 1 ≤ dC a b (crs z) :=
    fun z => g1_le a b hb (crs z) (pp z) (h z) (i z)
  have hpos := fun z => dC_pos a b hb (crs z)
  have hsup : ∀ z, Sup (dC a b (crs z)) (mC (dC a b (crs z))) (crsW a b (crs z)) := fun z => crsM_sup (a := a) (b := b) 0 (crs z)
  have hQ := pt_DqB a b hc hp hh hi
  have hT0 := pt_πT a b hb hc hp hs hh hi
  have hL0 := pt_πL a b hb hc hp hs hh hi
  obtain ⟨hT1, hL1⟩ := pt_πRZ a b hb hc hp hs ht hh hhp hacc hi
  have hC0 := pm_cinZ a b hb hc hp hs ht hh hhp hi
  have hC1 := pm_cinG a b hb hc hp hs (add_c ht (const_c 1)) hh hhp hi
    (πf := fun z => πRZ a b (crs z) (pp z) (h z) (acc z))
    (pt_πRZ a b hb hc hp hs ht hh hhp hacc (sub_c hi (const_c 1))).2
    (pm_icomZ a b hb hc hp (add_c ht (const_c 1)) hh hhp)
  have hR0 := pt_derR hS hW hV hT0 hg hgd hpos hsup
  have hR1 := pt_derR hS hW hV hT1 hg hgd hpos hsup
  have hmT := pt_mergeT hS hW hV hQ hT0 hT1 hC0 hC1
  have hmL := pt_mergeL hS hW hV hR0 hR1 hL0 hL1 hC0 hC1
  obtain ⟨hcT, hcL⟩ := pt_canonP hd hg1 (π := fun z => (⟨_, _⟩ : LPf)) hmT hmL
  obtain ⟨hkT, hkL⟩ := pt_clampLP hd (BC_c a b hc) hg1 hcT hcL (witE_c a b 13 hc) hg1d (fun z => witE_len a b 13 (crs z))
  exact poly_stepEnts hd hg1 hkT hkL (witE_c a b 13 hc) hg1d (fun z => witE_len a b 13 (crs z))

/-- **The merged entries are polynomial-time.** -/
theorem poly_entsMZ : Poly (fun z => entsMZ a b (crs z) (pp z) (st z) (t z) (h z) (acc z)) := by
  unfold entsMZ
  have hc' : Poly (fun x : α × ℕ => crs x.1) := Poly.comp hc Poly.fst
  have hp' : Poly (fun x : α × ℕ => pp x.1) := Poly.comp hp Poly.fst
  have hs' : Poly (fun x : α × ℕ => st x.1) := Poly.comp hs Poly.fst
  have ht' : Poly (fun x : α × ℕ => t x.1) := Poly.comp ht Poly.fst
  have hh' : Poly (fun x : α × ℕ => h x.1) := Poly.comp hh Poly.fst
  have ha' : Poly (fun x : α × ℕ => acc x.1) := Poly.comp hacc Poly.fst
  exact Poly.list_flatMap (f := fun z i => mStepZ a b (crs z) (pp z) (st z) (t z) (h z) (acc z) i)
    (poly_mStepZ a b hb hc' hp' hs' ht' hh' (fun x => hhp x.1) ha' Poly.snd)
    (range_c (lvZ_c a b hb hc hp hh))

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_uq3 -/
section

/-! # Corollary 6.16, part 66: polynomial time — chains of fresh proofs (`frFold`, `entsC`)

Generic: any polynomial-time chain `ss` whose steps all have `a ≤ 1` and `m = 0`. -/

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Parse

theorem getD_prop (ss : List (Step × ℕ)) (P : Step × ℕ → Prop) (h0 : P dSM) (h : ∀ s ∈ ss, P s) (j : ℕ) :
    P (ss.getD j dSM) := by
  rw [List.getD_eq_getElem?_getD]
  rcases hget : ss[j]? with _ | sm
  · simpa using h0
  · exact h sm (List.mem_of_getElem? hget)

theorem lenD_le (d g : ℕ) (hg : g ≤ 1) : len d g ≤ (d + 2) ^ 13 := by
  unfold len L0
  have h1 : 2 ^ g ≤ 2 := by calc 2 ^ g ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hg
                                _ = 2 := by norm_num
  calc 2 * d * d * 2 ^ g ≤ 2 * d * d * 2 := Nat.mul_le_mul_left _ h1
    _ ≤ (d + 2) ^ 2 * (d + 2) ^ 2 := by nlinarith
    _ = (d + 2) ^ 4 := by ring
    _ ≤ (d + 2) ^ 13 := Nat.pow_le_pow_right (by omega) (by norm_num)

section
variable {α : Type} [Coding α] [Inhabited α]

theorem repN_c {β : Type} [Coding β] [Inhabited β] (b : β) {n : α → ℕ} (hn : Poly n) {Wt : α → List Unit}
    (hW : Poly Wt) (hb : ∀ z, n z ≤ (Wt z).length) : Poly (fun z => List.replicate (n z) b) := by
  have e : (fun z => List.replicate (n z) b) = fun z => (List.range (n z)).map (fun _ => b) := by
    funext z; rw [List.map_const', List.length_range]
  rw [e]
  exact Poly.list_map (f := fun (_ : α) (_ : ℕ) => b) (const_c b) (range_bd_c hn hW hb)

/-- A witness of length `|ss| · M`. -/
def blkW {β : Type} (ss : List β) (M : ℕ) : List Unit := ss.flatMap (fun _ => List.replicate M ())

theorem blkW_len {β : Type} (ss : List β) (M : ℕ) : (blkW ss M).length = ss.length * M := by
  unfold blkW; induction ss with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]; ring

theorem blkW_c {β : Type} [Coding β] [Inhabited β] {ss : α → List β} (hss : Poly ss) {M : α → ℕ} (hM : Poly M)
    {Wt : α → List Unit} (hW : Poly Wt) (hMW : ∀ z, M z ≤ (Wt z).length) : Poly (fun z => blkW (ss z) (M z)) := by
  unfold blkW
  exact Poly.list_flatMap (f := fun z (_ : β) => List.replicate (M z) ())
    (repN_c () (Poly.comp hM Poly.fst) (Poly.comp hW Poly.fst) (fun y => hMW y.1)) hss

/-- **A fresh base step (`m = 0`) is polynomial-time.** -/
theorem poly_hstep0 {dd B : α → ℕ} {L : α → List Unit} (hS : SzOK dd L) (hpos : ∀ z, 0 < dd z) {W V : α → Mat}
    (hWm : PM W) (hVm : PM V) (hB : Poly B) {sm : α → Step × ℕ} (hsm : Poly sm)
    (h01 : ∀ z, (sm z).1.1 ≤ 1 ∧ (sm z).2 = 0) {Y : α → Vec} (hY : PV Y) {Wt : α → List Unit} (hW : Poly Wt)
    (hWb : ∀ z, (dd z + 2) ^ 13 ≤ (Wt z).length) :
    Poly (fun z => stepEnts (dd z) (gOf (sm z)) (hstepP (dd z) (W z) (V z) (B z) (sm z) (Y z))) := by
  have e : ∀ z, hstepP (dd z) (W z) (V z) (B z) (sm z) (Y z) =
      clampLP (dd z) (B z) (gOf (sm z)) (canonP (dd z) (gOf (sm z))
        ⟨baseT (dd z) (W z) (V z) (sm z).1.1 (tauOf (sm z).1.2) (sm z).1.2.length
            (clampV (len (dd z) (gOf (sm z))) (Y z)),
          baseL (dd z) (W z) (V z) (sm z).1.1 (tauOf (sm z).1.2) (sm z).1.2.length
            (clampV (len (dd z) (gOf (sm z))) (Y z))⟩) := by
    intro z; unfold hstepP; rw [show (sm z).2 = 0 from (h01 z).2]; rfl
  simp only [e]
  have hdd := hS.hd
  have hst : Poly (fun z => (sm z).1) := Poly.comp (f := fun x : Step × ℕ => x.1) (g := sm) Poly.fst hsm
  have ha : Poly (fun z => (sm z).1.1) := Poly.comp (f := fun x : Step => x.1) (g := fun z => (sm z).1) Poly.fst hst
  have hts : Poly (fun z => (sm z).1.2) :=
    Poly.comp (f := fun x : Step => x.2) (g := fun z => (sm z).1) Poly.snd hst
  have hm : Poly (fun z => (sm z).2) := Poly.comp (f := fun x : Step × ℕ => x.2) (g := sm) Poly.snd hsm
  have hg : Poly (fun z => gOf (sm z)) := add_c ha hm
  have hg1 : ∀ z, gOf (sm z) ≤ 1 := fun z => by have := h01 z; unfold gOf; omega
  have hgd : ∀ z, gOf (sm z) ≤ dd z := fun z => (hg1 z).trans (hpos z)
  have hx : PV (fun z => clampV (len (dd z) (gOf (sm z))) (Y z)) :=
    pv_clampV (lenD_c hdd hg hg1) hY hW (fun z => (lenD_le _ _ (hg1 z)).trans (hWb z))
  have hT := pt_baseT hS hWm hVm ha (fun z => (h01 z).1) hts hx
  have hL := (pt_baseRL hS hWm hVm ha (fun z => (h01 z).1) hts hx).2
  obtain ⟨hcT, hcL⟩ := pt_canonP hdd hg (π := fun z => (⟨_, _⟩ : LPf)) hT hL
  obtain ⟨hkT, hkL⟩ := pt_clampLP hdd hB hg hcT hcL hW hgd hWb
  exact poly_stepEnts hdd hg hkT hkL hW hgd hWb

variable {dd M : α → ℕ} (hdd : Poly dd) (hM : Poly M) {ss : α → List (Step × ℕ)} (hss : Poly ss)
  (ha1 : ∀ z, ∀ s ∈ ss z, s.1.1 ≤ 1 ∧ s.2 = 0) {Wt : α → List Unit} (hW : Poly Wt)
  (hMW : ∀ z, M z ≤ (Wt z).length) (hWb : ∀ z, (dd z + 2) ^ 13 ≤ (Wt z).length)
include hdd hM hss ha1 hW hMW hWb

omit hdd hM hss hW hMW hWb in
theorem a1_getD (z : α) (j : ℕ) : ((ss z).getD j dSM).1.1 ≤ 1 ∧ ((ss z).getD j dSM).2 = 0 :=
  getD_prop (ss z) (fun s => s.1.1 ≤ 1 ∧ s.2 = 0) (by simp) (ha1 z) j

omit hdd hM hss hW hMW hWb in
theorem g1_getD (z : α) (j : ℕ) : gOf ((ss z).getD j dSM) ≤ 1 := by
  have := a1_getD ha1 z j; unfold gOf; omega

theorem poly_frNext {acc : α → List ℤ} (hacc : Poly acc) {j : α → ℕ} (hj : Poly j) :
    Poly (fun z => frNext (dd z) (M z) (ss z) (acc z) (j z)) := by
  have hs : Poly (fun z => (ss z).getD (j z) dSM) := lgetD_c dSM hss hj
  have hst : Poly (fun z => ((ss z).getD (j z) dSM).1) :=
    Poly.comp (f := fun x : Step × ℕ => x.1) (g := fun z => (ss z).getD (j z) dSM) Poly.fst hs
  have ha : Poly (fun z => ((ss z).getD (j z) dSM).1.1) :=
    Poly.comp (f := fun x : Step => x.1) (g := fun z => ((ss z).getD (j z) dSM).1) Poly.fst hst
  have hm : Poly (fun z => ((ss z).getD (j z) dSM).2) :=
    Poly.comp (f := fun x : Step × ℕ => x.2) (g := fun z => (ss z).getD (j z) dSM) Poly.snd hs
  have hg : Poly (fun z => gOf ((ss z).getD (j z) dSM)) := add_c ha hm
  have hY : PV (fun z => vecOf (blk (M z) (acc z) (j z))) :=
    pv_vecOf (take_c (drop_c hacc (mul_c hj hM)) hM)
  have hcl : PV (fun z => clampV (len (dd z) (gOf ((ss z).getD (j z) dSM))) (vecOf (blk (M z) (acc z) (j z)))) :=
    pv_clampV (lenD_c hdd hg (fun z => g1_getD ha1 z (j z))) hY hW
      (fun z => (lenD_le _ _ (g1_getD ha1 z (j z))).trans (hWb z))
  have hbw : PV (fun z => bwS (dd z) ((ss z).getD (j z) dSM).1
      (clampV (len (dd z) (gOf ((ss z).getD (j z) dSM))) (vecOf (blk (M z) (acc z) (j z))))) :=
    pv_bwS hdd hst (fun z => (a1_getD ha1 z (j z)).1) hcl
  have hr : Poly (fun z => List.range (M z)) := range_bd_c hM hW hMW
  exact Poly.list_map (f := fun z l => bwS (dd z) ((ss z).getD (j z) dSM).1
      (clampV (len (dd z) (gOf ((ss z).getD (j z) dSM))) (vecOf (blk (M z) (acc z) (j z)))) l) hbw hr

theorem poly_frOp {acc : α → List ℤ} (hacc : Poly acc) {j : α → ℕ} (hj : Poly j) :
    Poly (fun z => frOp (dd z) (M z) ((ss z).length * M z) (ss z) (acc z) (j z)) := by
  unfold frOp
  have hE : Poly (fun z => (ss z).length * M z) := mul_c (len_c hss) hM
  have hWE := blkW_c hss hM hW hMW
  have hr : Poly (fun z => List.replicate ((ss z).length * M z) (0 : ℤ)) :=
    repN_c 0 hE hWE (fun z => (blkW_len _ _).ge)
  exact take_c (app_c (app_c (take_c hacc (mul_c (add_c hj (const_c 1)) hM))
    (poly_frNext hdd hM hss ha1 hW hMW hWb hacc hj)) hr) hE

/-- **The block fold of a fresh chain is polynomial-time.** -/
theorem poly_frFold {X0 : α → List ℤ} (hX0 : Poly X0) : Poly (fun z => frFold (dd z) (M z) (ss z) (X0 z)) := by
  unfold frFold
  have hE : Poly (fun z => (ss z).length * M z) := mul_c (len_c hss) hM
  have hWE := blkW_c hss hM hW hMW
  have hr : Poly (fun z => List.replicate ((ss z).length * M z) (0 : ℤ)) :=
    repN_c 0 hE hWE (fun z => (blkW_len _ _).ge)
  have hop : Poly (fun p : α × (List ℤ × ℕ) =>
      frOp (dd p.1) (M p.1) ((ss p.1).length * M p.1) (ss p.1) p.2.1 p.2.2) :=
    poly_frOp (Poly.comp hdd Poly.fst) (Poly.comp hM Poly.fst) (Poly.comp hss Poly.fst) (fun p => ha1 p.1)
      (Poly.comp hW Poly.fst) (fun p => hMW p.1) (fun p => hWb p.1) (Poly.comp Poly.fst Poly.snd)
      (Poly.comp Poly.snd Poly.snd)
  have hxs : Poly (fun z => List.range ((ss z).length - 1)) :=
    range_bd_c (sub_c (len_c hss) (const_c 1)) hss (fun z => Nat.sub_le _ _)
  have hg0 : Poly (fun z => frInit ((ss z).length * M z) (X0 z)) := by
    unfold frInit; exact take_c (app_c hX0 hr) hE
  exact fold_clamp_c (op := fun z acc j => frOp (dd z) (M z) ((ss z).length * M z) (ss z) acc j) hop hxs hg0 hE
    (const_c 1) hWE (fun z => (blkW_len _ _).ge)

/-- **The entries of a fresh chain are polynomial-time.** -/
theorem poly_entsC {L : α → List Unit} (hS : SzOK dd L) (hpos : ∀ z, 0 < dd z) {W V : α → Mat} (hWm : PM W)
    (hVm : PM V) {B : α → ℕ} (hB : Poly B) {X0 : α → List ℤ} (hX0 : Poly X0) :
    Poly (fun z => entsC (dd z) (W z) (V z) (B z) (M z) (ss z) (X0 z)) := by
  unfold entsC
  have hF := poly_frFold hdd hM hss ha1 hW hMW hWb hX0
  have hM' : Poly (fun y : α × ℕ => M y.1) := Poly.comp hM Poly.fst
  have hsm : Poly (fun y : α × ℕ => (ss y.1).getD y.2 dSM) := lgetD_c dSM (Poly.comp hss Poly.fst) Poly.snd
  have hY : PV (fun y : α × ℕ => vecOf (blk (M y.1) (frFold (dd y.1) (M y.1) (ss y.1) (X0 y.1)) y.2)) :=
    pv_vecOf (take_c (drop_c (Poly.comp hF Poly.fst) (mul_c Poly.snd hM')) hM')
  exact Poly.list_flatMap (f := fun z j => stepEnts (dd z) (gOf ((ss z).getD j dSM))
      (hstepP (dd z) (W z) (V z) (B z) ((ss z).getD j dSM) (vecOf (blk (M z) (frFold (dd z) (M z) (ss z) (X0 z)) j))))
    (poly_hstep0 (hS.lift Poly.fst) (fun y => hpos y.1) (pm_comp hWm Poly.fst) (pm_comp hVm Poly.fst)
      (Poly.comp hB Poly.fst) hsm (fun y => a1_getD ha1 y.1 y.2) hY (Poly.comp hW Poly.fst) (fun y => hWb y.1))
    (range_c hss)

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_uq4 -/
section

/-! # Corollary 6.16, part 67: polynomial time — the packed merge in the clamped context -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

section
variable (a b : ℕ) (crs pp st : List Bool) (ℓ t h : ℕ) (acc : List ℤ)

def yLZ : List Bool := (st.drop (offsC (dC a b crs) (wC a b crs) (rrC crs pp) h + 1)).take (widthR (rrC crs pp) h)
def yRZ : List Bool := (acc.take (widthR (rrC crs pp) h)).map (fun v => decide (v = 1))
def frZ : List (Step × ℕ) := (levR (L0 (dC a b crs)) (rrC crs pp) (h + 1)).map (fun s => (s, 0))
def X0Z : List ℤ := matL (2 * L0 (dC a b crs)) (cat2 (L0 (dC a b crs)) (ew (yLZ a b crs pp st h)) (ew (yRZ crs pp h acc)))
def entsFZ : List ℤ :=
  entsC (dC a b crs) (crsW a b crs) (crsV a b crs) (BC a b crs) (2 * L0 (dC a b crs)) (frZ a b crs pp h)
    (X0Z a b crs pp st h acc)

/-- **The packed merge, clamped context.** -/
def mergeZ : List ℤ :=
  ((((evalR ((rrC crs pp).2.2.getD h (0, [], [])) (yLZ a b crs pp st h ++ yRZ crs pp h acc)).map b01) ++
    (entsMZ a b crs pp st t h acc ++ entsFZ a b crs pp st h acc)) ++ List.replicate ℓ 0).take ℓ

end

/-- The update tables read from `pp`. -/
abbrev UZ (a b : ℕ) (crs pp : List Bool) : ℕ → ℕ → Mat := CuB (dC a b crs) (wC a b crs) (DC a b crs pp) 0 (ppB pp)
abbrev PZ (a b : ℕ) (crs pp : List Bool) : ℕ → ℕ → Mat := CuB (dC a b crs) (wC a b crs) (DC a b crs pp) 1 (ppB pp)

theorem mergeP_Z (a b : ℕ) (crs pp st : List Bool) (ℓ t h : ℕ) (acc : List ℤ) (hh : h ≤ (rrC crs pp).1) :
    mergeP (dC a b crs) (wC a b crs) (XZ a b crs pp) (crsW a b crs) (crsV a b crs) (BC a b crs) ℓ
      (QZ a b crs pp) (UZ a b crs pp) (PZ a b crs pp) st t h acc = mergeZ a b crs pp st ℓ t h acc := by
  have ho : offsG (dC a b crs) (wC a b crs) (XZ a b crs pp).D h = offsC (dC a b crs) (wC a b crs) (rrC crs pp) h :=
    offsG_eq _ _ _ _ (by omega)
  unfold mergeP mergeZ entsF entsFZ entsC X0s X0Z yLs yLZ yRs yRZ frZ
  rw [ho, entsM_eq a b crs pp st t h acc hh]
  rfl

end PPADSIS.SubexpSIS.U6

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Parse

theorem twoL0_le (d : ℕ) : 2 * L0 d ≤ (d + 2) ^ 13 := by
  have := lenD_le d 1 le_rfl
  have e : len d 1 = 2 * L0 d := by unfold len; ring
  omega

theorem b01_c {α : Type} [Coding α] {x : α → Bool} (hx : Poly x) : Poly (fun z => b01 (x z)) := by
  unfold b01; exact Poly.ite_prop (eqtrue_c hx) (const_c 1) (const_c 0)

section
variable (a b : ℕ) (hb : 1 ≤ b) {α : Type} [Coding α] [Inhabited α] {crs pp st : α → List Bool} (hc : Poly crs)
  (hp : Poly pp) (hs : Poly st) {h : α → ℕ} (hh : Poly h)
include hb hc hp hs hh

theorem poly_yLZ : Poly (fun z => yLZ a b (crs z) (pp z) (st z) (h z)) := by
  unfold yLZ
  exact take_c (drop_c hs (add_c (offsZ_c a b hb hc hp hh) (const_c 1))) (poly_widthR (rrC_c hc hp) hh)

omit hb hs in
theorem poly_yRZ {acc : α → List ℤ} (hacc : Poly acc) : Poly (fun z => yRZ (crs z) (pp z) (h z) (acc z)) := by
  unfold yRZ
  exact Poly.list_map (f := fun (_ : α) (v : ℤ) => decide (v = 1)) (ieq_c Poly.snd (const_c 1))
    (take_c hacc (poly_widthR (rrC_c hc hp) hh))

omit hs in
theorem poly_frZ : Poly (fun z => frZ a b (crs z) (pp z) (h z)) := by
  have e : (fun z => frZ a b (crs z) (pp z) (h z)) =
      fun z => (levR (LwZ a b (crs z)).length (rrC (crs z) (pp z)) (h z + 1)).map (fun s => (s, 0)) := by
    funext z; rw [LwZ_len]; rfl
  rw [e]
  exact Poly.list_map (f := fun (_ : α) (s : Step) => (s, 0)) (Poly.pair Poly.snd (const_c 0))
    (poly_levR (LwZ_c a b hc) (rrC_c hc hp) (add_c hh (const_c 1)))

omit hb hc hp hs hh in
theorem frZ_facts (crs pp : List Bool) (h : ℕ) : ∀ s ∈ frZ a b crs pp h, s.1.1 ≤ 1 ∧ s.2 = 0 := by
  intro s hs
  unfold frZ at hs
  simp only [List.mem_map] at hs
  obtain ⟨s', hs', rfl⟩ := hs
  exact ⟨levR_a _ _ _ s' hs', rfl⟩

variable {acc : α → List ℤ} (hacc : Poly acc)
include hacc

theorem poly_X0Z : Poly (fun z => X0Z a b (crs z) (pp z) (st z) (h z) (acc z)) := by
  unfold X0Z matL
  have hd := dC_c a b hc
  have hL0 : Poly (fun z => L0 (dC a b (crs z))) := L0_c hd hd hd
  have hM : Poly (fun z => 2 * L0 (dC a b (crs z))) := mul_c (const_c 2) hL0
  have hL0' : Poly (fun y : α × ℕ => L0 (dC a b (crs y.1))) :=
    Poly.comp (f := fun z => L0 (dC a b (crs z))) (g := (Prod.fst : α × ℕ → α)) hL0 Poly.fst
  have hl : PV (fun z => ew (yLZ a b (crs z) (pp z) (st z) (h z))) := pv_ew (poly_yLZ a b hb hc hp hs hh)
  have hr : PV (fun z => ew (yRZ (crs z) (pp z) (h z) (acc z))) := pv_ew (poly_yRZ hc hp hh hacc)
  have hcat : PV (fun z => cat2 (L0 (dC a b (crs z))) (ew (yLZ a b (crs z) (pp z) (st z) (h z)))
      (ew (yRZ (crs z) (pp z) (h z) (acc z)))) := by
    unfold PV cat2
    exact Poly.ite_prop (Poly.nat_lt_comp Poly.snd hL0') hl (pv_app hr Poly.fst (sub_c Poly.snd hL0'))
  exact Poly.list_map (f := fun z l => cat2 (L0 (dC a b (crs z))) (ew (yLZ a b (crs z) (pp z) (st z) (h z)))
      (ew (yRZ (crs z) (pp z) (h z) (acc z))) l) hcat
    (range_bd_c hM (witE_c a b 13 hc) (fun z => (twoL0_le _).trans (witE_len a b 13 (crs z))))

theorem poly_entsFZ : Poly (fun z => entsFZ a b (crs z) (pp z) (st z) (h z) (acc z)) := by
  unfold entsFZ
  have hd := dC_c a b hc
  have hS : SzOK (fun z => dC a b (crs z)) (fun z => witE a b 8 (crs z)) :=
    ⟨hd, witE_c a b 8 hc, fun z => witE_len a b 8 (crs z)⟩
  exact poly_entsC (M := fun z => 2 * L0 (dC a b (crs z))) hd (mul_c (const_c 2) (L0_c hd hd hd))
    (poly_frZ a b hb hc hp hh) (fun z => frZ_facts a b (crs z) (pp z) (h z))
    (witE_c a b 13 hc) (fun z => (twoL0_le _).trans (witE_len a b 13 (crs z)))
    (fun z => witE_len a b 13 (crs z)) hS (fun z => dC_pos a b hb (crs z)) (pm_crsW a b hc) (pm_crsV a b hc)
    (BC_c a b hc) (poly_X0Z a b hb hc hp hs hh hacc)

/-- **The packed merge is polynomial-time** (for `h ≤ p` and a length bounded by a witness). -/
theorem poly_mergeZ {t : α → ℕ} (ht : Poly t) (hhp : ∀ z, h z ≤ (rrC (crs z) (pp z)).1) {ℓ : α → ℕ} (hℓ : Poly ℓ)
    {Wℓ : α → List Unit} (hWℓ : Poly Wℓ) (hℓW : ∀ z, ℓ z ≤ (Wℓ z).length) :
    Poly (fun z => mergeZ a b (crs z) (pp z) (st z) (ℓ z) (t z) (h z) (acc z)) := by
  have hrr := rrC_c hc hp
  have hyL : Poly (fun z => yLZ a b (crs z) (pp z) (st z) (h z)) := poly_yLZ a b hb hc hp hs hh
  have hyR : Poly (fun z => yRZ (crs z) (pp z) (h z) (acc z)) := poly_yRZ hc hp hh hacc
  have hM : Poly (fun z => entsMZ a b (crs z) (pp z) (st z) (t z) (h z) (acc z)) :=
    poly_entsMZ a b hb hc hp hs ht hh hhp hacc
  have hF : Poly (fun z => entsFZ a b (crs z) (pp z) (st z) (h z) (acc z)) := poly_entsFZ a b hb hc hp hs hh hacc
  have hR : Poly (fun z => List.replicate (ℓ z) (0 : ℤ)) := repN_c 0 hℓ hWℓ hℓW
  have hy : Poly (fun z => yLZ a b (crs z) (pp z) (st z) (h z) ++ yRZ (crs z) (pp z) (h z) (acc z)) := app_c hyL hyR
  have hcr : Poly (fun z => (rrC (crs z) (pp z)).2.2.getD (h z) (0, [], [])) := poly_crAt hrr hh
  have hev : Poly (fun z => evalR ((rrC (crs z) (pp z)).2.2.getD (h z) (0, [], []))
      (yLZ a b (crs z) (pp z) (st z) (h z) ++ yRZ (crs z) (pp z) (h z) (acc z))) :=
    Poly.comp (f := fun x : CR × List Bool => evalR x.1 x.2)
      (g := fun z => ((rrC (crs z) (pp z)).2.2.getD (h z) (0, [], []),
        yLZ a b (crs z) (pp z) (st z) (h z) ++ yRZ (crs z) (pp z) (h z) (acc z))) evalR_poly (Poly.pair hcr hy)
  have hmap : Poly (fun z => (evalR ((rrC (crs z) (pp z)).2.2.getD (h z) (0, [], []))
      (yLZ a b (crs z) (pp z) (st z) (h z) ++ yRZ (crs z) (pp z) (h z) (acc z))).map b01) :=
    Poly.list_map (f := fun (_ : α) (x : Bool) => b01 x) (b01_c Poly.snd) hev
  have h1 : Poly (fun z => entsMZ a b (crs z) (pp z) (st z) (t z) (h z) (acc z) ++
      entsFZ a b (crs z) (pp z) (st z) (h z) (acc z)) := app_c hM hF
  have h2 := app_c (app_c hmap h1) hR
  unfold mergeZ
  exact take_c h2 hℓ

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_uq5 -/
section

/-! # Corollary 6.16, part 68: polynomial time — the leaf and the carry fold in the clamped context -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

section
variable (a b : ℕ) (crs pp st : List Bool) (ℓ t : ℕ)

/-- **The packed leaf, clamped context.** -/
def leafZ : List ℤ :=
  (((evalR (rrC crs pp).2.1 (bitsBE (rrC crs pp).1 t)).map b01 ++
    entsC (dC a b crs) (crsW a b crs) (crsV a b crs) (BC a b crs) (2 * L0 (dC a b crs))
      (levsMR (L0 (dC a b crs)) (rrC crs pp) 0) (matL (2 * L0 (dC a b crs)) (inp (dC a b crs) (rrC crs pp).1 t 0))) ++
    List.replicate ℓ 0).take ℓ

def actvZ (h : ℕ) : Bool :=
  (List.range (h + 1)).all (fun h' => st.getD (offsC (dC a b crs) (wC a b crs) (rrC crs pp) h') false)

def carryOpZ (acc : List ℤ) (h : ℕ) : List ℤ :=
  if actvZ a b crs pp st (min h (rrC crs pp).1) then mergeZ a b crs pp st ℓ t (min h (rrC crs pp).1) acc else acc

/-- **The carry, clamped context.** -/
def carryZ : List ℤ :=
  (List.range ((rrC crs pp).1 + 1)).foldl (fun acc h => clampL ℓ (BC a b crs) (carryOpZ a b crs pp st ℓ t acc h))
    (clampL ℓ (BC a b crs) (leafZ a b crs pp ℓ t))

end

theorem leafP_Z (a b : ℕ) (crs pp : List Bool) (ℓ t : ℕ) :
    leafP (dC a b crs) (XZ a b crs pp) (crsW a b crs) (crsV a b crs) (BC a b crs) ℓ t = leafZ a b crs pp ℓ t := by
  unfold leafP leafZ XZ cuR cdR
  dsimp only

theorem actv_Z (a b : ℕ) (crs pp st : List Bool) (h : ℕ) (hh : h ≤ (rrC crs pp).1) :
    actv (dC a b crs) (wC a b crs) (XZ a b crs pp) st h = actvZ a b crs pp st h := by
  unfold actv actvZ
  rw [show (XZ a b crs pp).D = cdR (dC a b crs) (rrC crs pp) from rfl]
  have e : ∀ h' ∈ List.range (h + 1), st.getD (offsG (dC a b crs) (wC a b crs) (cdR (dC a b crs) (rrC crs pp)) h') false =
      st.getD (offsC (dC a b crs) (wC a b crs) (rrC crs pp) h') false := by
    intro h' hh'
    rw [List.mem_range] at hh'
    rw [offsG_eq _ _ _ _ (by omega)]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall₂_congr (fun h' hh' => by rw [e h' hh'])

theorem clampL_idem (E Bd : ℕ) (T : List ℤ) : clampL E Bd (clampL E Bd T) = clampL E Bd T := by
  by_cases h : T.length = E ∧ T.all (fun x => decide (x.natAbs ≤ Bd)) = true
  · have e : clampL E Bd T = T := if_pos h
    rw [e, e]
  · have e : clampL E Bd T = List.replicate E 0 := if_neg h
    rw [e]
    exact clampL_eq _ _ _ (by simp) (by intro x hx; rw [List.eq_of_mem_replicate hx]; simp)

theorem foldl_congr_mem {β γ : Type} (f g : γ → β → γ) (xs : List β) (h : ∀ x ∈ xs, ∀ acc, f acc x = g acc x)
    (init : γ) : xs.foldl f init = xs.foldl g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp) init]
    exact ih (fun y hy acc => h y (by simp [hy]) acc) _

theorem foldl_clamp_ite {β : Type} (E Bd : ℕ) (c : β → Bool) (f : List ℤ → β → List ℤ) (xs : List β)
    (init : List ℤ) (hinit : clampL E Bd init = init) :
    xs.foldl (fun acc x => if c x then clampL E Bd (f acc x) else acc) init =
      xs.foldl (fun acc x => clampL E Bd (if c x then f acc x else acc)) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hc : c x = true
    · simp only [hc, if_true]
      exact ih _ (clampL_idem _ _ _)
    · simp only [hc, Bool.false_eq_true, if_false]
      rw [hinit]
      exact ih _ hinit

/-- **The carry in the clamped context.** -/
theorem carryP_Z (a b : ℕ) (crs pp st : List Bool) (ℓ t : ℕ) :
    carryP (dC a b crs) (wC a b crs) (XZ a b crs pp) (crsW a b crs) (crsV a b crs) (BC a b crs) ℓ
      (QZ a b crs pp) (UZ a b crs pp) (PZ a b crs pp) st t = carryZ a b crs pp st ℓ t := by
  unfold carryP carryZ carryOpP
  rw [leafP_Z]
  have hp : (XZ a b crs pp).D.p = (rrC crs pp).1 := rfl
  rw [hp, foldl_clamp_ite]
  · refine foldl_congr_mem _ _ _ (fun h hh acc => ?_) _
    rw [List.mem_range] at hh
    have hm : min h (rrC crs pp).1 = h := min_eq_left (by omega)
    unfold carryOpZ
    rw [hm, actv_Z a b crs pp st h (by omega), mergeP_Z a b crs pp st ℓ t h acc (by omega)]
  · exact clampL_idem _ _ _

end PPADSIS.SubexpSIS.U6

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Parse

theorem levsMR0_facts (L : ℕ) (rr : RR) : ∀ s ∈ levsMR L rr 0, s.1.1 ≤ 1 ∧ s.2 = 0 := by
  intro sm hsm
  simp only [levsMR, zero_add, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_map] at hsm
  obtain ⟨s, hs, rfl⟩ := hsm
  exact ⟨levR_a L rr 0 s hs, rfl⟩

theorem hwitP (crs pp : List Bool) : (rrC crs pp).1 + 1 ≤ (wit3 crs).length := by
  have := rrC_p crs pp; have := wit3_len crs; omega

section
variable {α : Type} [Coding α] [Inhabited α]

theorem bitsBEn_c {n K : α → ℕ} (hn : Poly n) (hK : Poly K) {Wt : α → List Unit} (hW : Poly Wt)
    (hb : ∀ z, n z ≤ (Wt z).length) : Poly (fun z => bitsBE (n z) (K z)) := by
  have e : (fun z => bitsBE (n z) (K z)) = fun z => bitsBE ((List.range (n z)).map (fun _ => false)).length (K z) := by
    funext z; simp
  rw [e]
  exact bitsBE1_c (Poly.list_map (f := fun (_ : α) (_ : ℕ) => false) (const_c false) (range_bd_c hn hW hb)) hK

theorem pv_iota {p : α → ℕ} (hp : Poly p) {A : α → List Bool} (hA : Poly A) : PV (fun z => iota (p z) (A z)) := by
  unfold PV iota
  have hp' : Poly (fun y : α × ℕ => p y.1) := Poly.comp hp Poly.fst
  exact Poly.ite_prop (Poly.nat_eq_comp Poly.snd (const_c 0)) (const_c 1)
    (Poly.ite_prop (Poly.nat_le_comp Poly.snd hp')
      (Poly.ite_prop (eqtrue_c (lgetD_c false (Poly.comp hA Poly.fst) (sub_c Poly.snd (const_c 1)))) (const_c 1)
        (const_c 0)) (const_c 0))

end

section
variable (a b : ℕ) (hb : 1 ≤ b) {α : Type} [Coding α] [Inhabited α] {crs pp st : α → List Bool} (hc : Poly crs)
  (hp : Poly pp) (hs : Poly st) {t : α → ℕ} (ht : Poly t) {ℓ : α → ℕ} (hℓ : Poly ℓ)
  {Wℓ : α → List Unit} (hWℓ : Poly Wℓ) (hℓW : ∀ z, ℓ z ≤ (Wℓ z).length)
include hb hc hp ht hℓ hWℓ hℓW

omit hb hc hp ht hℓ hWℓ hℓW in
theorem inp0_eq (d p K : ℕ) : inp d p K 0 = fun l => if l < L0 d then iota p (bitsBE p (K + l / L0 d)) (l % L0 d) else 0 := by
  funext l; simp [inp, len]

/-- **The packed leaf is polynomial-time.** -/
theorem poly_leafZ : Poly (fun z => leafZ a b (crs z) (pp z) (ℓ z) (t z)) := by
  have hd := dC_c a b hc
  have hrr := rrC_c hc hp
  have hpz : Poly (fun z => (rrC (crs z) (pp z)).1) := pZ_c hc hp
  have hbits : Poly (fun z => bitsBE (rrC (crs z) (pp z)).1 (t z)) :=
    bitsBEn_c hpz ht (wit3_c hc) (fun z => by have := hwitP (crs z) (pp z); omega)
  have hev : Poly (fun z => evalR (rrC (crs z) (pp z)).2.1 (bitsBE (rrC (crs z) (pp z)).1 (t z))) :=
    Poly.comp (f := fun x : CR × List Bool => evalR x.1 x.2)
      (g := fun z => ((rrC (crs z) (pp z)).2.1, bitsBE (rrC (crs z) (pp z)).1 (t z))) evalR_poly
      (Poly.pair (Poly.comp (f := fun x : RR => x.2.1) (g := fun z => rrC (crs z) (pp z))
        (Poly.comp Poly.fst Poly.snd) hrr) hbits)
  have hmap : Poly (fun z => (evalR (rrC (crs z) (pp z)).2.1 (bitsBE (rrC (crs z) (pp z)).1 (t z))).map b01) :=
    Poly.list_map (f := fun (_ : α) (x : Bool) => b01 x) (b01_c Poly.snd) hev
  -- the chain
  have hss : Poly (fun z => levsMR (L0 (dC a b (crs z))) (rrC (crs z) (pp z)) 0) := by
    have := poly_levsMR (LwZ_c a b hc) hrr (const_c 0)
    have e : (fun z => levsMR (LwZ a b (crs z)).length (rrC (crs z) (pp z)) (min 0 (LwZ a b (crs z)).length)) =
        fun z => levsMR (L0 (dC a b (crs z))) (rrC (crs z) (pp z)) 0 := by
      funext z; rw [LwZ_len, Nat.zero_min]; rfl
    rwa [e] at this
  have hL0 : Poly (fun z => L0 (dC a b (crs z))) := L0_c hd hd hd
  have hM : Poly (fun z => 2 * L0 (dC a b (crs z))) := mul_c (const_c 2) hL0
  have hMW : ∀ z, 2 * L0 (dC a b (crs z)) ≤ (witE a b 13 (crs z)).length :=
    fun z => (twoL0_le _).trans (witE_len a b 13 (crs z))
  have hX : PV (fun z => inp (dC a b (crs z)) (rrC (crs z) (pp z)).1 (t z) 0) := by
    simp only [inp0_eq]
    unfold PV
    have hL0' : Poly (fun y : α × ℕ => L0 (dC a b (crs y.1))) :=
      Poly.comp (f := fun z => L0 (dC a b (crs z))) (g := (Prod.fst : α × ℕ → α)) hL0 Poly.fst
    have hp' : Poly (fun y : α × ℕ => (rrC (crs y.1) (pp y.1)).1) :=
      Poly.comp (f := fun z => (rrC (crs z) (pp z)).1) (g := (Prod.fst : α × ℕ → α)) hpz Poly.fst
    have hB : Poly (fun y : α × ℕ => bitsBE (rrC (crs y.1) (pp y.1)).1 (t y.1 + y.2 / L0 (dC a b (crs y.1)))) :=
      bitsBEn_c hp' (add_c (Poly.comp ht Poly.fst) (div_c Poly.snd hL0')) (Poly.comp (wit3_c hc) Poly.fst)
        (fun y => by have := hwitP (crs y.1) (pp y.1); omega)
    have hio := pv_iota hp' hB
    exact Poly.ite_prop (Poly.nat_lt_comp Poly.snd hL0') (pv_app hio Poly.identity (mod_c Poly.snd hL0'))
      (const_c 0)
  have hX0 : Poly (fun z => matL (2 * L0 (dC a b (crs z))) (inp (dC a b (crs z)) (rrC (crs z) (pp z)).1 (t z) 0)) := by
    unfold matL
    exact Poly.list_map (f := fun z l => inp (dC a b (crs z)) (rrC (crs z) (pp z)).1 (t z) 0 l) hX
      (range_bd_c hM (witE_c a b 13 hc) hMW)
  have hS : SzOK (fun z => dC a b (crs z)) (fun z => witE a b 8 (crs z)) :=
    ⟨hd, witE_c a b 8 hc, fun z => witE_len a b 8 (crs z)⟩
  have hE : Poly (fun z => entsC (dC a b (crs z)) (crsW a b (crs z)) (crsV a b (crs z)) (BC a b (crs z))
      (2 * L0 (dC a b (crs z))) (levsMR (L0 (dC a b (crs z))) (rrC (crs z) (pp z)) 0)
      (matL (2 * L0 (dC a b (crs z))) (inp (dC a b (crs z)) (rrC (crs z) (pp z)).1 (t z) 0))) :=
    poly_entsC (M := fun z => 2 * L0 (dC a b (crs z))) hd hM hss (fun z => levsMR0_facts _ _)
      (witE_c a b 13 hc) hMW (fun z => witE_len a b 13 (crs z)) hS (fun z => dC_pos a b hb (crs z))
      (pm_crsW a b hc) (pm_crsV a b hc) (BC_c a b hc) hX0
  have hR : Poly (fun z => List.replicate (ℓ z) (0 : ℤ)) := repN_c 0 hℓ hWℓ hℓW
  have h2 := app_c (app_c hmap hE) hR
  unfold leafZ
  exact take_c h2 hℓ

include hs in
/-- **The carry is polynomial-time.** -/
theorem poly_carryZ : Poly (fun z => carryZ a b (crs z) (pp z) (st z) (ℓ z) (t z)) := by
  have hpz : Poly (fun z => (rrC (crs z) (pp z)).1) := pZ_c hc hp
  -- the operation, on `α × (List ℤ × ℕ)`
  have hc' : Poly (fun x : α × (List ℤ × ℕ) => crs x.1) := Poly.comp hc Poly.fst
  have hp' : Poly (fun x : α × (List ℤ × ℕ) => pp x.1) := Poly.comp hp Poly.fst
  have hs' : Poly (fun x : α × (List ℤ × ℕ) => st x.1) := Poly.comp hs Poly.fst
  have ht' : Poly (fun x : α × (List ℤ × ℕ) => t x.1) := Poly.comp ht Poly.fst
  have hℓ' : Poly (fun x : α × (List ℤ × ℕ) => ℓ x.1) := Poly.comp hℓ Poly.fst
  have hW' : Poly (fun x : α × (List ℤ × ℕ) => Wℓ x.1) := Poly.comp hWℓ Poly.fst
  have hacc : Poly (fun x : α × (List ℤ × ℕ) => x.2.1) := Poly.comp Poly.fst Poly.snd
  have hm : Poly (fun x : α × (List ℤ × ℕ) => min x.2.2 (rrC (crs x.1) (pp x.1)).1) :=
    min_c (Poly.comp Poly.snd Poly.snd) (Poly.comp (f := fun z => (rrC (crs z) (pp z)).1)
      (g := (Prod.fst : α × (List ℤ × ℕ) → α)) hpz Poly.fst)
  have hmp : ∀ x : α × (List ℤ × ℕ), min x.2.2 (rrC (crs x.1) (pp x.1)).1 ≤ (rrC (crs x.1) (pp x.1)).1 :=
    fun x => min_le_right _ _
  have hmerge := poly_mergeZ a b hb hc' hp' hs' hm hacc ht' hmp hℓ' hW' (fun x => hℓW x.1)
  have hoff : Poly (fun y : (α × (List ℤ × ℕ)) × ℕ => (st y.1.1).getD
      (offsC (dC a b (crs y.1.1)) (wC a b (crs y.1.1)) (rrC (crs y.1.1) (pp y.1.1)) y.2) false) :=
    lgetD_c false (Poly.comp (f := fun x : α × (List ℤ × ℕ) => st x.1)
        (g := (Prod.fst : (α × (List ℤ × ℕ)) × ℕ → α × (List ℤ × ℕ))) hs' Poly.fst)
      (offsZ_c a b hb (Poly.comp (f := fun x : α × (List ℤ × ℕ) => crs x.1)
        (g := (Prod.fst : (α × (List ℤ × ℕ)) × ℕ → α × (List ℤ × ℕ))) hc' Poly.fst)
        (Poly.comp (f := fun x : α × (List ℤ × ℕ) => pp x.1)
        (g := (Prod.fst : (α × (List ℤ × ℕ)) × ℕ → α × (List ℤ × ℕ))) hp' Poly.fst) Poly.snd)
  have hact : Poly (fun x : α × (List ℤ × ℕ) => actvZ a b (crs x.1) (pp x.1) (st x.1) (min x.2.2 (rrC (crs x.1) (pp x.1)).1)) := by
    unfold actvZ
    exact all_range_c (p := fun y : (α × (List ℤ × ℕ)) × ℕ => (st y.1.1).getD
        (offsC (dC a b (crs y.1.1)) (wC a b (crs y.1.1)) (rrC (crs y.1.1) (pp y.1.1)) y.2) false) hoff
      (add_c hm (const_c 1)) (Poly.comp (wit3_c hc) Poly.fst)
      (fun x => by have := hwitP (crs x.1) (pp x.1); have := hmp x; omega)
  have hop : Poly (fun x : α × (List ℤ × ℕ) => carryOpZ a b (crs x.1) (pp x.1) (st x.1) (ℓ x.1) (t x.1) x.2.1 x.2.2) := by
    unfold carryOpZ
    exact Poly.ite_prop (eqtrue_c hact) hmerge hacc
  have hxs : Poly (fun z => List.range ((rrC (crs z) (pp z)).1 + 1)) :=
    range_bd_c (add_c hpz (const_c 1)) (wit3_c hc) (fun z => hwitP (crs z) (pp z))
  unfold carryZ
  exact fold_clamp_c (op := fun z acc h => carryOpZ a b (crs z) (pp z) (st z) (ℓ z) (t z) acc h) hop hxs
    (poly_leafZ a b hb hc hp ht hℓ hWℓ hℓW) hℓ (BC_c a b hc) hWℓ hℓW

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_uq6 -/
section

/-! # Corollary 6.16, part 69: the word-level `Update` `uZ`, its agreement with `updP`, and polynomial time -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

section
variable (a b : ℕ) (crs pp st : List Bool) (ℓ : ℕ) (cr : List ℤ)

def decTZ : ℕ := valBE (st.take ((rrC crs pp).1 + 1))

def hstarZ : ℕ :=
  (List.range ((rrC crs pp).1 + 1)).findIdx (fun h => !st.getD (offsC (dC a b crs) (wC a b crs) (rrC crs pp) h) false)

def slotOutZ (h : ℕ) : List Bool :=
  if h < hstarZ a b crs pp st then List.replicate (min (slotLenC (dC a b crs) (wC a b crs) (rrC crs pp) h) ℓ) false
  else if h = hstarZ a b crs pp st then
    true :: ((cr.take (widthR (rrC crs pp) h)).map (fun v => decide (v = 1)) ++
      entsBits (wC a b crs) ((cr.drop (widthR (rrC crs pp) h)).take (nodeSz (dC a b crs) (lvC (dC a b crs) (rrC crs pp) h))))
  else (st.drop (offsC (dC a b crs) (wC a b crs) (rrC crs pp) h)).take (slotLenC (dC a b crs) (wC a b crs) (rrC crs pp) h)

def updGZ : List Bool :=
  if decide (st.length = ℓ) && decide (offsC (dC a b crs) (wC a b crs) (rrC crs pp) ((rrC crs pp).1 + 1) ≤ ℓ) &&
      decide (decTZ crs pp st < 2 ^ (rrC crs pp).1) then
    ((bitsBE ((rrC crs pp).1 + 1) (decTZ crs pp st + 1) ++
      (List.range ((rrC crs pp).1 + 1)).flatMap (fun h => slotOutZ a b crs pp st ℓ cr (min h (rrC crs pp).1))) ++
      List.replicate ℓ false).take ℓ
  else st

/-- **The word-level `Update`** (from `crs`, `pp` and the state). -/
def uZ : List Bool :=
  if st.length = ℓC a b crs then
    updGZ a b crs pp st st.length (carryZ a b crs pp st st.length (decTZ crs pp st))
  else st

end

theorem hstar_Z (a b : ℕ) (crs pp st : List Bool) :
    hstar (dC a b crs) (wC a b crs) (XZ a b crs pp) st = hstarZ a b crs pp st := by
  unfold hstar hstarZ
  exact findIdx_congr _ _ _ (fun h hh => by
    rw [List.mem_range] at hh
    change h < (rrC crs pp).1 + 1 at hh
    rw [show offsG (dC a b crs) (wC a b crs) (XZ a b crs pp).D h = offsC (dC a b crs) (wC a b crs) (rrC crs pp) h from
      offsG_eq _ _ _ _ (by omega)])

theorem slotLenC_le (d w : ℕ) (rr : RR) (h : ℕ) (hh : h ≤ rr.1) : slotLenC d w rr h ≤ offsC d w rr (rr.1 + 1) := by
  unfold offsC
  rw [min_self]
  have := Finset.single_le_sum (f := fun h' => slotLenC d w rr (min h' rr.1)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (show h < rr.1 + 1 by omega))
  simp only [min_eq_left hh] at this
  omega

theorem slotOut_Z (a b : ℕ) (crs pp st : List Bool) (ℓ : ℕ) (cr : List ℤ) (h : ℕ) (hh : h ≤ (rrC crs pp).1)
    (hℓ : offsC (dC a b crs) (wC a b crs) (rrC crs pp) ((rrC crs pp).1 + 1) ≤ ℓ) :
    slotOutG (dC a b crs) (wC a b crs) (XZ a b crs pp) cr st h = slotOutZ a b crs pp st ℓ cr h := by
  have hl : slotLenG (dC a b crs) (wC a b crs) (XZ a b crs pp).D h = slotLenC (dC a b crs) (wC a b crs) (rrC crs pp) h :=
    (slotLenC_eq _ _ _ _ hh).symm
  have hv : (XZ a b crs pp).D.lv h = lvC (dC a b crs) (rrC crs pp) h := (lvC_eq _ _ _ hh).symm
  have ho : offsG (dC a b crs) (wC a b crs) (XZ a b crs pp).D h = offsC (dC a b crs) (wC a b crs) (rrC crs pp) h :=
    offsG_eq _ _ _ _ (by omega)
  have hm : min (slotLenC (dC a b crs) (wC a b crs) (rrC crs pp) h) ℓ = slotLenC (dC a b crs) (wC a b crs) (rrC crs pp) h :=
    min_eq_left ((slotLenC_le _ _ _ h hh).trans hℓ)
  unfold slotOutG slotOutZ
  rw [hstar_Z, hl, hv, ho, hm]
  rfl

theorem updG_Z (a b : ℕ) (crs pp st : List Bool) (ℓ : ℕ) (cr : List ℤ) :
    updG (dC a b crs) (wC a b crs) (XZ a b crs pp) ℓ cr st = updGZ a b crs pp st ℓ cr := by
  have ho : offsG (dC a b crs) (wC a b crs) (XZ a b crs pp).D ((XZ a b crs pp).D.p + 1) =
      offsC (dC a b crs) (wC a b crs) (rrC crs pp) ((rrC crs pp).1 + 1) := offsG_eq _ _ _ _ le_rfl
  have hdec : decTG (XZ a b crs pp).D st = decTZ crs pp st := rfl
  have hp : (XZ a b crs pp).D.p = (rrC crs pp).1 := rfl
  unfold updG updGZ
  rw [ho, hdec, hp]
  split_ifs with hg
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨-, hoff⟩, -⟩ := hg
    have hfl : (List.range ((rrC crs pp).1 + 1)).flatMap (slotOutG (dC a b crs) (wC a b crs) (XZ a b crs pp) cr st) =
        (List.range ((rrC crs pp).1 + 1)).flatMap (fun h => slotOutZ a b crs pp st ℓ cr (min h (rrC crs pp).1)) :=
      List.flatMap_congr (fun h hh => by
        rw [List.mem_range] at hh
        rw [min_eq_left (by omega)]
        exact slotOut_Z a b crs pp st ℓ cr h (by omega) hoff)
    rw [hfl]
  · rfl

/-- **`uZ` is the formula-level `Update`** on the context read from `(crs, pp)`, for states of length `ℓ`. -/
theorem uZ_eq (a b : ℕ) (crs pp st : List Bool) :
    uZ a b crs pp st = updP (dC a b crs) (wC a b crs) (XZ a b crs pp) (crsW a b crs) (crsV a b crs) (BC a b crs)
      (ℓC a b crs) (QZ a b crs pp) (UZ a b crs pp) (PZ a b crs pp) st := by
  unfold uZ updP
  split_ifs with hl
  · rw [carryP_Z, updG_Z, hl]
    rfl
  · unfold updG
    rw [if_neg (by simp [hl])]

end PPADSIS.SubexpSIS.U6

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Parse

section
variable {α : Type} [Coding α] [Inhabited α]

theorem itoNat_c {f : α → ℤ} (hf : Poly f) : Poly (fun z => (f z).toNat) := by
  have e : (fun z => (f z).toNat) = fun z => if f z < 0 then 0 else (f z).natAbs := by
    funext z; split_ifs with h
    · exact Int.toNat_of_nonpos (le_of_lt h)
    · push Not at h; omega
  rw [e]; exact Poly.ite_prop (ilt_c hf (const_c 0)) (const_c 0) (inatAbs_c hf)

end

/-- A witness of length `≥ w`. -/
def wWit (a b : ℕ) (crs : List Bool) : List Unit := (Nat.bits (BC a b crs)).map (fun _ => ()) ++ [(), ()]

theorem wC_le_wWit (a b : ℕ) (crs : List Bool) : wC a b crs ≤ (wWit a b crs).length := by
  have := wC_sub a b crs
  simp only [wWit, List.length_append, List.length_map, Nat.size_eq_bits_len, List.length_cons, List.length_nil]
  omega

section
variable (a b : ℕ) (hb : 1 ≤ b) {α : Type} [Coding α] [Inhabited α] {crs pp st : α → List Bool} (hc : Poly crs)
  (hp : Poly pp) (hs : Poly st)

include hc in
theorem wWit_c : Poly (fun z => wWit a b (crs z)) := by
  unfold wWit
  exact app_c (unitmap_c (Poly.comp bits_poly (BC_c a b hc))) (const_c _)

include hc in
theorem entsBits_c {E : α → List ℤ} (hE : Poly E) : Poly (fun z => entsBits (wC a b (crs z)) (E z)) := by
  unfold entsBits encI
  have hc' : Poly (fun y : α × ℤ => crs y.1) := Poly.comp hc Poly.fst
  have hw : Poly (fun y : α × ℤ => wC a b (crs y.1)) := wC_c a b hc'
  exact Poly.list_flatMap (f := fun z (v : ℤ) => bitsBE (wC a b (crs z)) (v + 2 ^ (wC a b (crs z) - 1)).toNat)
    (bitsBEn_c hw (itoNat_c (iadd_c Poly.snd (pow2w_c a b hc'))) (wWit_c a b hc') (fun y => wC_le_wWit a b (crs y.1)))
    hE

include hb hc hp in
theorem nodeSzZ_c {h : α → ℕ} (hh : Poly h) :
    Poly (fun z => nodeSz (dC a b (crs z)) (lvC (dC a b (crs z)) (rrC (crs z) (pp z)) (h z))) := by
  unfold nodeSz
  have hc2 : Poly (fun q : α × (Step × ℕ) => crs q.1) := Poly.comp hc Poly.fst
  have hst : Poly (fun q : α × (Step × ℕ) => stepSz (dC a b (crs q.1)) (q.2.1.1 + q.2.2)) :=
    stepSz_c (lam_c hc2) (N_c hc2) (dC_c a b hc2)
      (add_c (Poly.comp Poly.fst (Poly.comp Poly.fst Poly.snd)) (Poly.comp Poly.snd Poly.snd))
  exact natsum_list_c (f := fun z (sm : Step × ℕ) => stepSz (dC a b (crs z)) (sm.1.1 + sm.2))
    (lvZ_c a b hb hc hp hh) hst

include hb hc hp hs

omit hb in
theorem decTZ_c : Poly (fun z => decTZ (crs z) (pp z) (st z)) := by
  unfold decTZ; exact valBE_c (take_c hs (add_c (pZ_c hc hp) (const_c 1)))

theorem hstarZ_c : Poly (fun z => hstarZ a b (crs z) (pp z) (st z)) := by
  unfold hstarZ
  have hoff : Poly (fun y : α × ℕ => (st y.1).getD (offsC (dC a b (crs y.1)) (wC a b (crs y.1)) (rrC (crs y.1) (pp y.1)) y.2) false) :=
    lgetD_c false (Poly.comp hs Poly.fst) (offsZ_c a b hb (Poly.comp hc Poly.fst) (Poly.comp hp Poly.fst) Poly.snd)
  exact Poly.list_findIdx (f := fun z h => !(st z).getD (offsC (dC a b (crs z)) (wC a b (crs z)) (rrC (crs z) (pp z)) h) false)
    (Poly.comp Poly.bool_not hoff)
    (range_bd_c (add_c (pZ_c hc hp) (const_c 1)) (wit3_c hc) (fun z => hwitP (crs z) (pp z)))

variable {ℓ : α → ℕ} (hℓ : Poly ℓ) {Wℓ : α → List Unit} (hWℓ : Poly Wℓ) (hℓW : ∀ z, ℓ z ≤ (Wℓ z).length)
  {cr : α → List ℤ} (hcr : Poly cr)
include hℓ hWℓ hℓW hcr

theorem slotOutZ_c {h : α → ℕ} (hh : Poly h) : Poly (fun z => slotOutZ a b (crs z) (pp z) (st z) (ℓ z) (cr z) (h z)) := by
  have hrr := rrC_c hc hp
  have hhs := hstarZ_c a b hb hc hp hs
  have hsl : Poly (fun z => slotLenC (dC a b (crs z)) (wC a b (crs z)) (rrC (crs z) (pp z)) (h z)) :=
    Poly.comp (f := fun y : α × ℕ => slotLenC (dS a b (crsLN (crs y.1)).1 (crsLN (crs y.1)).2)
      (U6.wS a b (crsLN (crs y.1)).1 (crsLN (crs y.1)).2) (rrC (crs y.1) (pp y.1)) y.2) (g := fun z => (z, h z))
      (slotLenC_c a b hb hc hp) (Poly.pair Poly.identity hh)
  have hwid : Poly (fun z => widthR (rrC (crs z) (pp z)) (h z)) := poly_widthR hrr hh
  have h1 : Poly (fun z => List.replicate (min (slotLenC (dC a b (crs z)) (wC a b (crs z)) (rrC (crs z) (pp z)) (h z)) (ℓ z)) false) :=
    repN_c false (min_c hsl hℓ) hWℓ (fun z => (min_le_right _ _).trans (hℓW z))
  have hy : Poly (fun z => ((cr z).take (widthR (rrC (crs z) (pp z)) (h z))).map (fun v => decide (v = 1))) :=
    Poly.list_map (f := fun (_ : α) (v : ℤ) => decide (v = 1)) (ieq_c Poly.snd (const_c 1)) (take_c hcr hwid)
  have he : Poly (fun z => entsBits (wC a b (crs z)) (((cr z).drop (widthR (rrC (crs z) (pp z)) (h z))).take
      (nodeSz (dC a b (crs z)) (lvC (dC a b (crs z)) (rrC (crs z) (pp z)) (h z))))) :=
    entsBits_c a b hc (take_c (drop_c hcr hwid) (nodeSzZ_c a b hb hc hp hh))
  have h2 : Poly (fun z => true :: (((cr z).take (widthR (rrC (crs z) (pp z)) (h z))).map (fun v => decide (v = 1)) ++
      entsBits (wC a b (crs z)) (((cr z).drop (widthR (rrC (crs z) (pp z)) (h z))).take
        (nodeSz (dC a b (crs z)) (lvC (dC a b (crs z)) (rrC (crs z) (pp z)) (h z)))))) :=
    cons_c (const_c true) (app_c hy he)
  have h3 : Poly (fun z => ((st z).drop (offsC (dC a b (crs z)) (wC a b (crs z)) (rrC (crs z) (pp z)) (h z))).take
      (slotLenC (dC a b (crs z)) (wC a b (crs z)) (rrC (crs z) (pp z)) (h z))) :=
    take_c (drop_c hs (offsZ_c a b hb hc hp hh)) hsl
  unfold slotOutZ
  exact Poly.ite_prop (Poly.nat_lt_comp hh hhs) h1 (Poly.ite_prop (Poly.nat_eq_comp hh hhs) h2 h3)

theorem updGZ_c : Poly (fun z => updGZ a b (crs z) (pp z) (st z) (ℓ z) (cr z)) := by
  have hpz : Poly (fun z => (rrC (crs z) (pp z)).1) := pZ_c hc hp
  have hdec := decTZ_c hc hp hs
  have hpow : Poly (fun z => 2 ^ (rrC (crs z) (pp z)).1) :=
    powW_c (const_c 2) hpz (wit3_c hc) (fun z => by have := hwitP (crs z) (pp z); omega)
  have hg : Poly (fun z => decide ((st z).length = ℓ z) &&
      decide (offsC (dC a b (crs z)) (wC a b (crs z)) (rrC (crs z) (pp z)) ((rrC (crs z) (pp z)).1 + 1) ≤ ℓ z) &&
      decide (decTZ (crs z) (pp z) (st z) < 2 ^ (rrC (crs z) (pp z)).1)) :=
    band_c (band_c (Poly.nat_eq_comp (len_c hs) hℓ)
      (Poly.nat_le_comp (offsZ_c a b hb hc hp (add_c hpz (const_c 1))) hℓ)) (Poly.nat_lt_comp hdec hpow)
  have hbits : Poly (fun z => bitsBE ((rrC (crs z) (pp z)).1 + 1) (decTZ (crs z) (pp z) (st z) + 1)) :=
    bitsBEn_c (add_c hpz (const_c 1)) (add_c hdec (const_c 1)) (wit3_c hc) (fun z => hwitP (crs z) (pp z))
  have hm : Poly (fun y : α × ℕ => min y.2 (rrC (crs y.1) (pp y.1)).1) :=
    min_c Poly.snd (Poly.comp (f := fun z => (rrC (crs z) (pp z)).1) (g := (Prod.fst : α × ℕ → α)) hpz Poly.fst)
  have hsl := slotOutZ_c a b hb (Poly.comp hc Poly.fst) (Poly.comp hp Poly.fst) (Poly.comp hs Poly.fst)
    (Poly.comp hℓ Poly.fst) (Poly.comp hWℓ Poly.fst) (fun y => hℓW y.1) (Poly.comp hcr Poly.fst) hm
  have hfl : Poly (fun z => (List.range ((rrC (crs z) (pp z)).1 + 1)).flatMap
      (fun h => slotOutZ a b (crs z) (pp z) (st z) (ℓ z) (cr z) (min h (rrC (crs z) (pp z)).1))) :=
    Poly.list_flatMap (f := fun z h => slotOutZ a b (crs z) (pp z) (st z) (ℓ z) (cr z) (min h (rrC (crs z) (pp z)).1))
      hsl (range_bd_c (add_c hpz (const_c 1)) (wit3_c hc) (fun z => hwitP (crs z) (pp z)))
  have hthen := take_c (app_c (app_c hbits hfl) (repN_c false hℓ hWℓ hℓW)) hℓ
  unfold updGZ
  exact Poly.ite_prop (eqtrue_c hg) hthen hs

end

section
variable (a b : ℕ) (hb : 1 ≤ b) {α : Type} [Coding α] [Inhabited α] {crs pp st : α → List Bool} (hc : Poly crs)
  (hp : Poly pp) (hs : Poly st)
include hb hc hp hs

/-- **The word-level `Update` is polynomial-time.** -/
theorem uZ_c : Poly (fun z => uZ a b (crs z) (pp z) (st z)) := by
  have hl : Poly (fun z => (st z).length) := len_c hs
  have hW : Poly (fun z => (st z).map (fun _ => ())) := unitmap_c hs
  have hlW : ∀ z, (st z).length ≤ ((st z).map (fun _ => ())).length := fun z => by simp
  have hcar := poly_carryZ a b hb hc hp hs (decTZ_c hc hp hs) hl hW hlW
  have hu := updGZ_c a b hb hc hp hs hl hW hlW hcar
  unfold uZ
  exact Poly.ite_prop (Poly.nat_eq_comp hl (ℓC_c a b hc)) hu hs

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_uq7 -/
section

/-! # Corollary 6.16, part 70: the word-level `Update` on honest states -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

/-- The update data of a representation is that of the circuit. -/
theorem cuR_rRep {d : ℕ} (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) : cuR d (rRep C) = cuOf d C := by
  unfold cuR cuOf
  rw [cdR_rRep C hC hL]
  congr 1
  · funext x; exact evalR_rep C.leaf x
  · funext h x
    have e := combAt_rep C (h + 1)
    simp only [Nat.add_sub_cancel] at e
    simp only [rRep]
    rw [e, evalR_rep]
  · funext h; exact levR_eq_all C hC hL (h + 1)

section
variable {a b : ℕ}

/-- **The word-level `Update` maps the honest state at `t` to the honest state at `t + 1`.** -/
theorem uZ_honest (hb : 1 ≤ b) (lam N : ℕ) (C : RTC) (hC : (scheme a b).Admissible lam N C) (crs : List Bool)
    (hs : (scheme a b).setup.InSupport (lam, N) crs) (t : ℕ) (ht : t < 2 ^ C.p) :
    uZ a b crs ((scheme a b).preprocess crs C)
        (encS (dS a b lam N) (wS a b lam N) C (ℓS a b lam N) t (slotsH (dS a b lam N) (crsW a b crs) (crsV a b crs) C t)) =
      encS (dS a b lam N) (wS a b lam N) C (ℓS a b lam N) (t + 1)
        (slotsH (dS a b lam N) (crsW a b crs) (crsV a b crs) C (t + 1)) := by
  obtain ⟨hLN, hd, hw, hWs, hVs, hWF, hL, hB, hBw, hℓ⟩ := ctx_facts hb lam N C hC crs hs
  obtain ⟨e1, e2⟩ := pp_parts (a := a) (b := b) crs C
  simp only [hLN] at e2
  have hp : C.p ≤ lam + 1 := by have := hC.2.1; simp only [scheme] at this; omega
  have hrr : parseR C.enc = rRep C := by have := parseR_enc C []; rwa [List.append_nil] at this
  have hR : rrC crs ((scheme a b).preprocess crs C) = rRep C := by
    unfold rrC; rw [e1, hrr, hLN, if_pos (by simp only [rRep]; exact hp)]
  have hdC : dC a b crs = dS a b lam N := by unfold dC; rw [hLN]
  have hwC : wC a b crs = wS a b lam N := by unfold wC; rw [hLN]
  have hBC : BC a b crs = BS a b lam N := by unfold BC; rw [hLN]
  have hℓC : ℓC a b crs = ℓS a b lam N := by unfold ℓC; rw [hLN]
  have hX : XZ a b crs ((scheme a b).preprocess crs C) = cuOf (dS a b lam N) C := by
    unfold XZ; rw [hR, hdC, cuR_rRep C hWF hL]
  have hDC : DC a b crs ((scheme a b).preprocess crs C) = cdOf (dS a b lam N) C := by
    unfold DC; rw [hR, hdC, cdR_rRep C hWF hL]
  have hpp : ppB ((scheme a b).preprocess crs C) =
      entsBits (wS a b lam N) (ppTab (dS a b lam N) (crsW a b crs) (crsV a b crs) (BS a b lam N) C) := by
    unfold ppB; exact e2
  rw [uZ_eq, hX, hdC, hwC, hBC, hℓC]
  refine updP_honest hd hw _ _ hWs hVs (crsM_bin _ _) (crsM_bin _ _) _ _ hWF hL hB hBw hℓ t ht _ _ _ ?_ ?_
  · intro h hh i hi
    have e : QZ a b crs ((scheme a b).preprocess crs C) h =
        DqB (dS a b lam N) (wS a b lam N) (cdOf (dS a b lam N) C)
          (entsBits (wS a b lam N) (ppTab (dS a b lam N) (crsW a b crs) (crsV a b crs) (BS a b lam N) C)) h := by
      unfold QZ; rw [hdC, hwC, hDC, hpp]
    rw [e]
    exact DqB_honest hd hw _ _ (crsM_bin _ _) (crsM_bin _ _) _ hBw C hWF hL hB h hh i hi
  · intro h hh c hc
    have e0 : UZ a b crs ((scheme a b).preprocess crs C) =
        CuB (dS a b lam N) (wS a b lam N) (cdOf (dS a b lam N) C) 0
          (entsBits (wS a b lam N) (ppTab (dS a b lam N) (crsW a b crs) (crsV a b crs) (BS a b lam N) C)) := by
      unfold UZ; rw [hdC, hwC, hDC, hpp]
    have e1' : PZ a b crs ((scheme a b).preprocess crs C) =
        CuB (dS a b lam N) (wS a b lam N) (cdOf (dS a b lam N) C) 1
          (entsBits (wS a b lam N) (ppTab (dS a b lam N) (crsW a b crs) (crsV a b crs) (BS a b lam N) C)) := by
      unfold PZ; rw [hdC, hwC, hDC, hpp]
    rw [e0, e1']
    exact CuB_honest hd hw _ _ (crsM_bin _ _) _ hBw C hB h hh c hc

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_out -/
section

/-! # Corollary 6.16, part 71: the word-level `Output` -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

/-- **The word-level `Output`**: the value stored in the root slot once the clock reads `2^p`. -/
def oZ (a b : ℕ) (crs pp st : List Bool) : Option (List Bool) :=
  if decTZ crs pp st = 2 ^ (rrC crs pp).1 then some (yLZ a b crs pp st (rrC crs pp).1) else none

section
variable {a b : ℕ}

/-- **The word-level `Output` on the honest final state.** -/
theorem oZ_honest (hb : 1 ≤ b) (lam N : ℕ) (C : RTC) (hC : (scheme a b).Admissible lam N C) (crs : List Bool)
    (hs : (scheme a b).setup.InSupport (lam, N) crs) :
    oZ a b crs ((scheme a b).preprocess crs C)
        (encS (dS a b lam N) (wS a b lam N) C (ℓS a b lam N) (2 ^ C.p)
          (slotsH (dS a b lam N) (crsW a b crs) (crsV a b crs) C (2 ^ C.p))) = some C.output := by
  obtain ⟨hLN, hd, hw, hWs, hVs, hWF, hL, hB, hBw, hℓ⟩ := ctx_facts hb lam N C hC crs hs
  obtain ⟨e1, -⟩ := pp_parts (a := a) (b := b) crs C
  have hp : C.p ≤ lam + 1 := by have := hC.2.1; simp only [scheme] at this; omega
  have hrr : parseR C.enc = rRep C := by have := parseR_enc C []; rwa [List.append_nil] at this
  have hR : rrC crs ((scheme a b).preprocess crs C) = rRep C := by
    unfold rrC; rw [e1, hrr, hLN, if_pos (by simp only [rRep]; exact hp)]
  have hdC : dC a b crs = dS a b lam N := by unfold dC; rw [hLN]
  have hwC : wC a b crs = wS a b lam N := by unfold wC; rw [hLN]
  set st := encS (dS a b lam N) (wS a b lam N) C (ℓS a b lam N) (2 ^ C.p)
    (slotsH (dS a b lam N) (crsW a b crs) (crsV a b crs) C (2 ^ C.p)) with hst
  have hdec : decTZ crs ((scheme a b).preprocess crs C) st = 2 ^ C.p := by
    unfold decTZ; rw [hR]
    exact decT_encS (C := C) _ _ _ (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hy : yLZ a b crs ((scheme a b).preprocess crs C) st (rrC crs ((scheme a b).preprocess crs C)).1 =
      (st.drop (offs (dS a b lam N) (wS a b lam N) C C.p + 1)).take (C.width C.p) := by
    unfold yLZ
    rw [hR, hdC, hwC]
    change (st.drop (offsC (dS a b lam N) (wS a b lam N) (rRep C) C.p + 1)).take (widthR (rRep C) C.p) = _
    rw [← offsG_eq _ _ _ _ (by simp only [rRep]; omega), cdR_rRep C hWF hL, widthR_eq C C.p]
    rfl
  have hS := good_honest hd (crsW a b crs) (crsV a b crs) hWs hVs (crsM_bin _ _) (crsM_bin _ _) _ hWF hL hB hBw
    (2 ^ C.p) le_rfl
  have hbit : bit (2 ^ C.p) C.p = true := by
    unfold bit; rw [Nat.div_self (Nat.two_pow_pos _)]; rfl
  have hn := congrArg NP.y (slotNP_honest hd hw (ℓS a b lam N) (2 ^ C.p) (crsW a b crs) (crsV a b crs) hS C.p le_rfl hbit)
  rw [Nat.div_self (Nat.two_pow_pos _), Nat.sub_self, hnode_root] at hn
  unfold oZ
  rw [hdec, hy, hR, if_pos (by simp only [rRep]), ← hn]
  rfl

end

end PPADSIS.SubexpSIS.U6

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Parse

section
variable (a b : ℕ) (hb : 1 ≤ b) {α : Type} [Coding α] [Inhabited α] {crs pp st : α → List Bool} (hc : Poly crs)
  (hp : Poly pp) (hs : Poly st)
include hb hc hp hs

/-- **The coded word-level `Output` is polynomial-time.** -/
theorem oZ_c : Poly (fun z => UUSNARG.encOpt (oZ a b (crs z) (pp z) (st z))) := by
  have hpz : Poly (fun z => (rrC (crs z) (pp z)).1) := pZ_c hc hp
  have e : (fun z => UUSNARG.encOpt (oZ a b (crs z) (pp z) (st z))) = fun z =>
      if decTZ (crs z) (pp z) (st z) = 2 ^ (rrC (crs z) (pp z)).1 then
        true :: yLZ a b (crs z) (pp z) (st z) (rrC (crs z) (pp z)).1 else [false] := by
    funext z; unfold oZ; split_ifs <;> rfl
  rw [e]
  have hpow : Poly (fun z => 2 ^ (rrC (crs z) (pp z)).1) :=
    powW_c (const_c 2) hpz (wit3_c hc) (fun z => by have := hwitP (crs z) (pp z); omega)
  exact Poly.ite_prop (Poly.nat_eq_comp (decTZ_c hc hp hs) hpow)
    (cons_c (const_c true) (poly_yLZ a b hb hc hp hs hpz)) (const_c [false])

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_sz1 -/
section

/-! # Corollary 6.16, part 72: polynomial bounds on the parameters (`d`, `w`, `ℓ`, the coin count) -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6P

/-! ### Bounds of the form `c · X^k` -/

theorem pbA {x y X c1 k1 c2 k2 : ℕ} (hX : 1 ≤ X) (hx : x ≤ c1 * X ^ k1) (hy : y ≤ c2 * X ^ k2) :
    x + y ≤ (c1 + c2) * X ^ (k1 + k2) := by
  have h1 : X ^ k1 ≤ X ^ (k1 + k2) := Nat.pow_le_pow_right hX (by omega)
  have h2 : X ^ k2 ≤ X ^ (k1 + k2) := Nat.pow_le_pow_right hX (by omega)
  calc x + y ≤ c1 * X ^ k1 + c2 * X ^ k2 := Nat.add_le_add hx hy
    _ ≤ c1 * X ^ (k1 + k2) + c2 * X ^ (k1 + k2) := Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (c1 + c2) * X ^ (k1 + k2) := by ring

theorem pbM {x y X c1 k1 c2 k2 : ℕ} (hx : x ≤ c1 * X ^ k1) (hy : y ≤ c2 * X ^ k2) :
    x * y ≤ (c1 * c2) * X ^ (k1 + k2) := by
  calc x * y ≤ (c1 * X ^ k1) * (c2 * X ^ k2) := Nat.mul_le_mul hx hy
    _ = (c1 * c2) * X ^ (k1 + k2) := by ring

theorem pbC (n X : ℕ) : n ≤ n * X ^ 0 := by simp

theorem pbX {x X : ℕ} (h : x ≤ X) : x ≤ 1 * X ^ 1 := by simpa using h

theorem pbP {x X c k : ℕ} (m : ℕ) (h : x ≤ c * X ^ k) : x ^ m ≤ c ^ m * X ^ (k * m) := by
  calc x ^ m ≤ (c * X ^ k) ^ m := Nat.pow_le_pow_left h m
    _ = c ^ m * X ^ (k * m) := by rw [mul_pow, ← pow_mul]

theorem pb_fin {x X c k : ℕ} (hX : 2 ≤ X) (h : x ≤ c * X ^ k) : x ≤ X ^ (c + k) := by
  have hc : c ≤ X ^ c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX c)
  calc x ≤ c * X ^ k := h
    _ ≤ X ^ c * X ^ k := Nat.mul_le_mul_right _ hc
    _ = X ^ (c + k) := by rw [pow_add]

theorem pow_size_le (n : ℕ) : 2 ^ Nat.size n ≤ 2 * n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hs := Nat.size_pos.2 hn
    have h1 : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.1 (by omega)
    have e : 2 ^ Nat.size n = 2 * 2 ^ (Nat.size n - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

/-! ### The parameters -/

section
variable {a b : ℕ}

theorem tS_le (lam N : ℕ) :
    tP a b (lam + 1) N ≤ (16 * 2 ^ (16 * (a + b + 1))) * (lam + N + 2) ^ 2 := by
  rw [tP_eq]
  have h1 : 2 ^ Nat.size (lam + 1 + N + 2) ≤ 4 * (lam + N + 2) := by
    have := pow_size_le (lam + 1 + N + 2); omega
  calc (2 ^ Nat.size (lam + 1 + N + 2)) ^ 2 * 2 ^ (16 * (a + b + 1)) ≤ (4 * (lam + N + 2)) ^ 2 * 2 ^ (16 * (a + b + 1)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 2)
    _ = (16 * 2 ^ (16 * (a + b + 1))) * (lam + N + 2) ^ 2 := by ring

theorem dS_eq' (lam N : ℕ) : dS a b lam N = 2 * tP a b (lam + 1) N ^ (a + b) := by
  unfold dS dP nP lqP; ring

/-- `d ≤ c · X^k`. -/
theorem dS_pb (a b : ℕ) : ∃ c k, ∀ lam N, dS a b lam N ≤ c * (lam + N + 2) ^ k :=
  ⟨_, _, fun lam N => by
    rw [dS_eq']; exact pbM (pbC 2 _) (pbP (a + b) (tS_le (a := a) (b := b) lam N))⟩

theorem lam3_le_dS (hb : 1 ≤ b) (lam N : ℕ) : lam + 3 ≤ dS a b lam N := by
  have hX : lam + 3 ≤ tP a b (lam + 1) N := by
    have h1 := tP_ge (a := a) (b := b) (lam + 1) N
    have h2 : lam + 1 + N + 2 ≤ (lam + 1 + N + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  rw [dS_eq']
  calc lam + 3 ≤ tP a b (lam + 1) N := hX
    _ ≤ tP a b (lam + 1) N ^ (a + b) := Nat.le_self_pow (by omega) _
    _ ≤ _ := by omega

theorem wS_le (lam N : ℕ) :
    wS a b lam N ≤ (8 * (uP a b (lam + 1) N * (a + b) + 1) + 6) * (9 * (3 * (lam + 1) + 1)) + 3 := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = uP a b (lam + 1) N * (a + b) + 1 := ⟨_, rfl⟩
  rw [← hδ]
  have hd : dP a b (lam + 1) N = 2 ^ δ := by rw [hδ]; exact dP_eq (lam + 1) N
  have hB : BS a b lam N ≤ 2 ^ ((8 * δ + 6) * (9 * (3 * (lam + 1) + 1))) := by
    simp only [BS, BP, hd, ← pow_mul]
    calc (Sz (2 ^ δ) (L0 (2 ^ δ) + 4)) ^ (9 * (3 * (lam + 1) + 1)) ≤ (2 ^ (8 * δ + 6)) ^ (9 * (3 * (lam + 1) + 1)) :=
          Nat.pow_le_pow_left (Sz_pow2 δ (by omega)) _
      _ = 2 ^ ((8 * δ + 6) * (9 * (3 * (lam + 1) + 1))) := by rw [← pow_mul]
  have hsz : Nat.size (BS a b lam N) ≤ (8 * δ + 6) * (9 * (3 * (lam + 1) + 1)) + 1 :=
    Nat.size_le.2 (lt_of_le_of_lt hB (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  unfold wS; omega

theorem uP_le (lam N : ℕ) : uP a b (lam + 1) N ≤ (2 * 2 + 16 * (a + b + 1)) * (lam + N + 2) ^ 1 := by
  have hs : Nat.size (lam + 1 + N + 2) ≤ lam + 1 + N + 2 := Nat.size_le.2 Nat.lt_two_pow_self
  rw [uP_def]; nlinarith

/-- `w ≤ c · X^k`. -/
theorem wS_pb (a b : ℕ) : ∃ c k, ∀ lam N, wS a b lam N ≤ c * (lam + N + 2) ^ k :=
  ⟨_, _, fun lam N => (wS_le lam N).trans (pbA (by omega)
    (pbM (pbA (by omega) (pbM (pbC 8 _) (pbA (by omega) (pbM (uP_le lam N) (pbC (a + b) _)) (pbC 1 _))) (pbC 6 _))
      (pbM (pbC 9 _) (pbA (by omega) (pbM (pbC 3 _) (pbA (by omega) (pbX (show lam ≤ lam + N + 2 by omega)) (pbC 1 _)))
        (pbC 1 _))))
    (pbC 3 _))⟩

/-- `ℓ ≤ c · X^k`. -/
theorem ℓS_pb (hb : 1 ≤ b) : ∃ c k, ∀ lam N, ℓS a b lam N ≤ c * (lam + N + 2) ^ k := by
  obtain ⟨cd, kd, hd⟩ := dS_pb a b
  obtain ⟨cw, kw, hw⟩ := wS_pb a b
  refine ⟨?c, ?k, fun lam N => ?_⟩
  pick_goal 3
  set X := lam + N + 2
  have hX1 : 1 ≤ X := by omega
  have hg : lam + 1 + 1 ≤ dS a b lam N := by have := lam3_le_dS (a := a) hb lam N; omega
  have hst : stepSz (dS a b lam N) (lam + 1 + 1) ≤ 2 * (dS a b lam N + 2) ^ 13 := by
    unfold stepSz; have := nT_le _ _ hg; have := nLc_le _ _ hg; omega
  have hd2 := pbA hX1 (hd lam N) (pbC 2 X)
  have hs := pbM (pbC 2 X) (pbP 13 hd2)
  have hl2 : lam + 1 + 1 ≤ 1 * X ^ 1 + 0 * X ^ 0 := by simp; omega
  have hl2' := pbA hX1 (pbX (show lam ≤ X by omega)) (pbC 2 X)
  have hN2 := pbA hX1 (pbX (show N ≤ X by omega)) (pbC 2 X)
  have hin := pbA hX1 (pbA hX1 (pbC 2 X) (pbX (show N ≤ X by omega)))
    (pbM (pbM (pbM hl2' hN2) (hst.trans hs)) (hw lam N))
  have := pbM hl2' hin
  unfold ℓS ellB
  exact this

/-- The number of coins `KS ≤ c · X^k`. -/
theorem KS_pb (a b : ℕ) : ∃ c k, ∀ lam N, KS a b lam N ≤ c * (lam + N + 2) ^ k := by
  obtain ⟨cd, kd, hd⟩ := dS_pb a b
  refine ⟨?c, ?k, fun lam N => ?_⟩
  pick_goal 3
  have ht := tS_le (a := a) (b := b) lam N
  unfold KS nS nP lqS lqP mS mC L0
  exact pbM (pbM (pbM (pbC 2 _) (pbP b ht)) (pbM (pbM (pbM (pbC 2 _) (hd lam N)) (hd lam N)) (hd lam N)))
    (pbM (pbC 2 _) (pbP a ht))

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_sz2 -/
section

/-! # Corollary 6.16, part 73: lengths of `C.enc`, `pp` and `crs` on honest contexts -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6P PPADSIS.SubexpSIS.Parse

theorem encNat_le (n : ℕ) : (encNat n).length ≤ 2 * n + 1 := by
  have h1 : (encNat n).length = 2 * Nat.size n + 1 := by
    simp [encNat, List.length_flatMap, Nat.size_eq_bits_len]; ring
  have h2 : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  omega

theorem encStr_len (x : List Bool) : (encStr x).length = 2 * x.length + 1 := by
  simp [encStr, List.length_flatMap]; ring

theorem flatMap_len_le {β γ : Type} (L : List β) (f : β → List γ) (M : ℕ) (h : ∀ x ∈ L, (f x).length ≤ M) :
    (L.flatMap f).length ≤ L.length * M := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    rw [Nat.succ_mul]; omega

theorem gate_enc_le (k : ℕ) (g : Gate) (hg : g.WF k) : g.enc.length ≤ 4 * k + 6 := by
  cases g with
  | const b => simp [Gate.enc]
  | not i => simp only [Gate.WF] at hg; simp only [Gate.enc, List.length_append]; have := encNat_le i; simp; omega
  | and i j =>
    simp only [Gate.WF] at hg; simp only [Gate.enc, List.length_append]
    have := encNat_le i; have := encNat_le j; simp; omega
  | or i j =>
    simp only [Gate.WF] at hg; simp only [Gate.enc, List.length_append]
    have := encNat_le i; have := encNat_le j; simp; omega

theorem outs_len_le' (D : Circuit) (hD : D.WF) : D.outs.length ≤ D.size := by
  have h1 : D.outs.toFinset ⊆ Finset.range (D.nIn + D.gates.length) := by
    intro o ho; rw [List.mem_toFinset] at ho; exact Finset.mem_range.2 (hD.2.1 o ho)
  have h2 := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup hD.2.2, Finset.card_range] at h2
  unfold Circuit.size; exact h2

theorem circ_enc_le (D : Circuit) (hD : D.WF) : D.enc.length ≤ 10 * (D.size + 1) ^ 2 := by
  have hs : D.size = D.nIn + D.gates.length := rfl
  have hg : (D.gates.flatMap Gate.enc).length ≤ D.gates.length * (4 * D.size + 6) := by
    refine flatMap_len_le _ _ _ (fun g hg => ?_)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
    exact (gate_enc_le _ _ (hD.1 k hk)).trans (by omega)
  have ho : (D.outs.flatMap encNat).length ≤ D.outs.length * (2 * D.size + 1) :=
    flatMap_len_le _ _ _ (fun o ho => (encNat_le o).trans (by have := hD.2.1 o ho; omega))
  have hol := outs_len_le' D hD
  have e1 := encNat_le D.nIn
  have e2 := encNat_le D.gates.length
  have e3 := encNat_le D.outs.length
  have hgl : D.gates.length ≤ D.size := by omega
  simp only [Circuit.enc, List.length_append]
  have m1 : D.gates.length * (4 * D.size + 6) ≤ D.size * (4 * D.size + 6) := Nat.mul_le_mul_right _ hgl
  have m2 : D.outs.length * (2 * D.size + 1) ≤ D.size * (2 * D.size + 1) := Nat.mul_le_mul_right _ hol
  nlinarith

theorem rtc_enc_le (C : RTC) (hC : C.WF) : C.enc.length ≤ 4 * C.p + 2 + (C.p + 1) * (10 * (C.size + 1) ^ 2) := by
  have hl : C.leaf.size ≤ C.size := by simp [RTC.size]
  have hc : ∀ D ∈ C.comb, D.enc.length ≤ 10 * (C.size + 1) ^ 2 := by
    intro D hD
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hD
    have hk' : k + 1 ≤ C.p := by rw [← hC.1]; omega
    have hwf := (hC.2.2.2 (k + 1) (by omega) hk').1
    have e : C.combAt (k + 1) = C.comb[k] := by
      simp only [RTC.combAt, Nat.add_sub_cancel]; rw [List.getD_eq_getElem _ _ hk]
    rw [e] at hwf
    refine (circ_enc_le _ hwf).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ ?_) 2))
    have : C.comb[k].size ∈ C.comb.map Circuit.size := List.mem_map.2 ⟨_, List.getElem_mem hk, rfl⟩
    have := List.le_sum_of_mem this
    simp only [RTC.size]; omega
  have h1 := flatMap_len_le C.comb Circuit.enc _ hc
  have h2 := circ_enc_le C.leaf hC.2.1
  have h3 : 10 * (C.leaf.size + 1) ^ 2 ≤ 10 * (C.size + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have e1 := encNat_le C.p
  have e2 := encNat_le C.comb.length
  have hcl := hC.1
  rw [hC.1] at h1
  simp only [RTC.enc, List.length_append]
  rw [hcl] at e2 ⊢
  nlinarith

section
variable {a b : ℕ}

theorem crs_len_le (lam N : ℕ) (crs : List Bool) (hs : (scheme a b).setup.InSupport (lam, N) crs) :
    crs.length ≤ 2 * lam + 2 * N + 2 + KS a b lam N := by
  obtain ⟨c, -, rfl⟩ := support_crs lam N crs hs
  simp only [List.length_append, encStr_len, unary, List.length_replicate, List.length_take]
  omega

theorem pp_len_le (hb : 1 ≤ b) (lam N : ℕ) (C : RTC) (hC : (scheme a b).Admissible lam N C) (crs : List Bool)
    (hs : (scheme a b).setup.InSupport (lam, N) crs) :
    ((scheme a b).preprocess crs C).length ≤
      2 * (4 * (lam + 1) + 2 + (lam + 1 + 1) * (10 * (N + 1) ^ 2)) + 1 +
        ((lam + 1 + 1) * ((lam + 1 + 1) * (N + 2)) * (dS a b lam N * dS a b lam N * dS a b lam N * dS a b lam N *
          dS a b lam N * dS a b lam N) + (lam + 1 + 1) * (2 * (lam + 1 + 1) * dS a b lam N * dS a b lam N)) * wS a b lam N := by
  have hLN := crsLN_support lam N crs hs
  have hp : C.p ≤ lam + 1 := by have := hC.2.1; simp only [scheme] at this; omega
  have hN : C.size ≤ N := hC.2.2
  have he := rtc_enc_le C hC.1
  have hc : (cTab (dS a b lam N) (crsW a b crs) (BS a b lam N) C).length = (C.p + 1) * EU (dS a b lam N) C.p :=
    flatten_len _ _ _ (fun q _ => cuFold_len _ _ _ _)
  simp only [scheme, hLN, List.length_append, encStr_len, entsBits_len, ppTab, qTab_len, hc]
  unfold SS E5 EU
  have h1 : C.enc.length ≤ 4 * (lam + 1) + 2 + (lam + 1 + 1) * (10 * (N + 1) ^ 2) :=
    he.trans (by gcongr <;> omega)
  gcongr <;> omega

/-- **All lengths on honest contexts are polynomial in `λ + N`.** -/
theorem len_pb (hb : 1 ≤ b) : ∃ c k, ∀ lam N (C : RTC), (scheme a b).Admissible lam N C → ∀ crs,
    (scheme a b).setup.InSupport (lam, N) crs →
    crs.length + ((scheme a b).preprocess crs C).length + ℓS a b lam N ≤ c * (lam + N + 2) ^ k := by
  obtain ⟨cd, kd, hd⟩ := dS_pb a b
  obtain ⟨cw, kw, hw⟩ := wS_pb a b
  obtain ⟨cl, kl, hl⟩ := ℓS_pb (a := a) hb
  obtain ⟨cK, kK, hK⟩ := KS_pb a b
  exact ⟨_, _, fun lam N C hC crs hs => by
    have X1 : 1 ≤ lam + N + 2 := by omega
    have hL : lam ≤ lam + N + 2 := by omega
    have hNN : N ≤ lam + N + 2 := by omega
    have hd' := hd lam N
    exact (Nat.add_le_add (Nat.add_le_add (crs_len_le lam N crs hs) (pp_len_le hb lam N C hC crs hs)) le_rfl).trans
      (pbA X1 (pbA X1
        (pbA X1 (pbA X1 (pbA X1 (pbM (pbC 2 _) (pbX hL)) (pbM (pbC 2 _) (pbX hNN))) (pbC 2 _)) (hK lam N))
        (pbA X1 (pbA X1 (pbM (pbC 2 _) (pbA X1 (pbA X1 (pbM (pbC 4 _) (pbA X1 (pbX hL) (pbC 1 _))) (pbC 2 _))
            (pbM (pbA X1 (pbA X1 (pbX hL) (pbC 1 _)) (pbC 1 _)) (pbM (pbC 10 _) (pbP 2 (pbA X1 (pbX hNN) (pbC 1 _))))))) (pbC 1 _))
          (pbM (pbA X1 (pbM (pbM (pbA X1 (pbA X1 (pbX hL) (pbC 1 _)) (pbC 1 _)) (pbM (pbA X1 (pbA X1 (pbX hL) (pbC 1 _)) (pbC 1 _)) (pbA X1 (pbX hNN) (pbC 2 _))))
              (pbM (pbM (pbM (pbM (pbM hd' hd') hd') hd') hd') hd'))
            (pbM (pbA X1 (pbA X1 (pbX hL) (pbC 1 _)) (pbC 1 _)) (pbM (pbM (pbM (pbC 2 _) (pbA X1 (pbA X1 (pbX hL) (pbC 1 _)) (pbC 1 _))) hd') hd')))
            (hw lam N))))
        (hl lam N))⟩

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.C3_line -/
section

/-! # The Bennett line, computably -/

namespace PPADSIS.SubexpSIS.Line
open PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse

/-! ### Sorting a configuration -/

def ins (x : ℕ) (l : List ℕ) : List ℕ := l.filter (fun y => decide (y < x)) ++ x :: l.filter (fun y => decide (x < y))
def srt (c : List ℕ) : List ℕ := c.foldl (fun l x => ins x l) []




/-- The sorted index set of step `k`. -/
def sI (L k : ℕ) : List ℕ := srt (cfgIt L k)



/-! ### The number of steps -/

def tern (n : ℕ) : ℕ := (Nat.bits n).foldr (fun b acc => (if b then 1 else 0) + 3 * acc) 0






/-! ### Computable successor, predecessor and meter -/

def memB (x : ℕ) (l : List ℕ) : Bool := !(l.filter (fun y => decide (y = x))).isEmpty
def eqN (a b : List ℕ) : Bool :=
  decide (a.length = b.length) && ((a.zip b).filter (fun p => !decide (p.1 = p.2))).isEmpty

section M
variable (Sf : List Bool → List Bool) (Vf : List Bool → ℕ → Bool) (v0 : List Bool) (L : ℕ)

def allV (c : List (List Bool × ℕ)) : Bool := (c.filter (fun p => !Vf p.1 p.2)).isEmpty
def validC (y : V) : Bool := decide (y.1 ≤ tern L + 1) && eqN (y.2.map Prod.snd) (sI L y.1) && allV Vf y.2
def lookC (c : List (List Bool × ℕ)) (i : ℕ) : List Bool :=
  ((c.filter (fun p => decide (p.2 = i))).map Prod.fst).head?.getD v0
def transC (A B : List ℕ) (c : List (List Bool × ℕ)) : List (List Bool × ℕ) :=
  B.map (fun i => (if memB i A then lookC v0 c i else Sf (lookC v0 c (i - 1)), i))
def succC (y : V) : V :=
  if validC Vf L y && decide (y.1 < tern L + 1) then (y.1 + 1, transC Sf v0 (cfgIt L y.1) (sI L (y.1 + 1)) y.2) else y
def predC (y : V) : V :=
  if validC Vf L y && decide (0 < y.1) then (y.1 - 1, transC Sf v0 (cfgIt L y.1) (sI L (y.1 - 1)) y.2) else y
def meterC (y : V) : ℕ := if validC Vf L y then y.1 + 1 else 0

end M




section C
variable (Sf : List Bool → List Bool) (Vf : List Bool → ℕ → Bool) (v0 : List Bool) (L : ℕ)






end C
end PPADSIS.SubexpSIS.Line

end

/-! ## Solutions.C3_linepoly -/
section

/-! # The computable line maps are polynomial-time -/

namespace PPADSIS.SubexpSIS.Line
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse

/-! ### Sorting -/





/-! ### The step count -/



/-! ### Building blocks -/

attribute [local irreducible] cfgIt srt tern evalR

section B
variable {α : Type} [Coding α] [Inhabited α]








/-- The verifier of a parsed instance: `V(v, i) = 1` with `i` written in `|v0|` bits. -/
def acc1 (o : List Bool) : Bool := decide (o.length = 1) && o.head?.getD false
def vF (ir : IR) (v : List Bool) (i : ℕ) : Bool := acc1 (evalR ir.2.2.1 (v ++ bitsBE ir.2.2.2.2.length i))



end B


/-! ### The maps of a parsed instance -/

def sF (ir : IR) : List Bool → List Bool := evalR ir.2.1
def succP (a : IR × V) : V := succC (sF a.1) (vF a.1) a.1.2.2.2.2 a.1.2.2.2.1 a.2
def predP (a : IR × V) : V := predC (sF a.1) (vF a.1) a.1.2.2.2.2 a.1.2.2.2.1 a.2
def meterP (a : IR × V) : ℕ := meterC (vF a.1) a.1.2.2.2.1 a.2

section Q
variable {α : Type} [Coding α] [Inhabited α]




end Q

attribute [local irreducible] sI validC transC




end PPADSIS.SubexpSIS.Line

end

/-! ## Solutions.C3_bits -/
section

/-! # The bit-string maps of the reduction -/

namespace PPADSIS.SubexpSIS.Concrete
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Line

def eqB (a b : List Bool) : Bool := decide (a.length = b.length) && ((a.zip b).filter (fun p => p.1 != p.2)).isEmpty


def nOf (ir : IR) : ℕ := ir.2.2.2.2.length
def canonB (a : IR × List Bool) : Bool :=
  decide (a.2.length = vLen (nOf a.1)) && eqB (encV (nOf a.1) (decV (nOf a.1) a.2)) a.2

/-! ### Agreement with the transferred line -/

section A
variable (I : RSVLInstance) (hW : I.WF)
include hW





end A

/-! ### Polynomial time -/

section P
variable {α : Type} [Coding α] [Inhabited α]


/-- A unary list of length `vLen |u| + 1`. -/
def uV (u : List Bool) : List Unit :=
  (List.range (nS u.length)).flatMap (fun _ => List.replicate (wS u.length) ()) ++ List.replicate (wC u.length + 1) ()




end P


attribute [local irreducible] encV decV succP predP meterP




attribute [local irreducible] canonB




end PPADSIS.SubexpSIS.Concrete

end

/-! ## Solutions.C3_R1 -/
section

/-! # The instance map `R1` -/

namespace PPADSIS.SubexpSIS.Reduction
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Line
open PPADSIS.SubexpSIS.Concrete

/-! ### Bridges (as in the proof of `searchRTC_polyTime_sized`) -/

noncomputable def wordProgram {f : List Bool → List Bool} (h : Poly f) : PolyProgram id id f :=
  ((BooleanLists.packProgram.comp h.program).comp BooleanLists.unpackProgram).congr _ (fun _ => rfl)

theorem ptc_of_poly {M : List Bool → List Bool} (h : Poly M) : QAlgorithms.Complexity.PolyTimeComputable M :=
  ⟨(wordProgram h).stock⟩

/-! ### Hard-wiring a suffix of the input -/

/-- Fix the last `|T|` inputs of `C` to `T` by constant gates (wire numbers are unchanged). -/
def hw (N : ℕ) (T : List Bool) (C : Circuit) : Circuit := ⟨N, T.map Gate.const ++ C.gates, C.outs⟩

theorem const_fold (T z : List Bool) : T.foldl (fun x y => x ++ [y]) z = z ++ T := by
  induction T generalizing z with
  | nil => simp
  | cons b T ih => simp only [List.foldl_cons]; rw [ih]; simp

theorem hw_eval (N : ℕ) (T : List Bool) (C : Circuit) (z : List Bool) : (hw N T C).eval z = C.eval (z ++ T) := by
  unfold hw Circuit.eval
  simp only [List.foldl_append, List.foldl_map, Gate.value, const_fold]

theorem hw_WF (N : ℕ) (T : List Bool) (C : Circuit) (hC : C.WF) (hn : C.nIn = N + T.length) : (hw N T C).WF := by
  obtain ⟨h1, h2, h3⟩ := hC
  refine ⟨fun k hk => ?_, fun o ho => ?_, h3⟩
  · simp only [hw, List.length_append, List.length_map] at hk ⊢
    rcases Nat.lt_or_ge k T.length with h | h
    · rw [List.getElem_append_left (by simpa using h)]; simp [Gate.WF]
    · rw [List.getElem_append_right (by simpa using h)]
      have := h1 (k - T.length) (by simp at h ⊢; omega)
      simp only [List.length_map] at this ⊢
      rw [hn, show N + T.length + (k - T.length) = N + k by omega] at this
      exact this
  · have := h2 o ho; simp [hw]; omega


/-! ### The word maps -/







/-! ### The circuit families -/



/-! ### The reduction -/



end PPADSIS.SubexpSIS.Reduction

end

/-! ## Solutions.Compile_main -/
section

namespace PPADSIS.SubexpSIS.Compile
open Turing CircuitLowerBound.Tab Classical
open OAI.MetricKMedian.Binary (Machine)

variable {M : Machine}

/-! ### Stack heights along a run -/



/-! ### Halting -/




/-! ### The initial configuration -/











/-! ### Injectivity of the wiring (independent of the input) -/



/-! ### The compiled circuit -/



variable (M)





variable {M}

theorem eval_eq_run (C : Circuit) (x : List Bool) :
    C.eval x = C.outs.map (fun o => (run C.gates x).getD o false) := rfl



/-! ### Size bounds -/




















/-! ### Polynomial bounds -/

section Bounds

theorem le_pow_self' (K X : ℕ) (hX : 2 ≤ X) : K ≤ X ^ K := (Nat.lt_pow_self (by omega)).le

theorem add_le_pow {a b X p : ℕ} (hX : 2 ≤ X) (ha : a ≤ X ^ p) (hb : b ≤ X ^ p) : a + b ≤ X ^ (p + 1) := by
  rw [pow_succ]; nlinarith

theorem mul_le_pow {a b X p q : ℕ} (ha : a ≤ X ^ p) (hb : b ≤ X ^ q) : a * b ≤ X ^ (p + q) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

theorem pow_mono' {X p q : ℕ} (hX : 1 ≤ X) (h : p ≤ q) : X ^ p ≤ X ^ q := Nat.pow_le_pow_right hX h

theorem poly_bound (p : Polynomial ℕ) : ∃ c, ∀ n, p.eval n ≤ (n + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c1, h1⟩ := hp
    obtain ⟨c2, h2⟩ := hq
    refine ⟨max c1 c2 + 1, fun n => ?_⟩
    rw [Polynomial.eval_add]
    exact add_le_pow (by omega) ((h1 n).trans (pow_mono' (by omega) (le_max_left _ _)))
      ((h2 n).trans (pow_mono' (by omega) (le_max_right _ _)))
  | monomial k a =>
    refine ⟨a + k, fun n => ?_⟩
    rw [Polynomial.eval_monomial]
    exact mul_le_pow (le_pow_self' a (n + 2) (by omega)) (Nat.pow_le_pow_left (by omega) k)

end Bounds


end PPADSIS.SubexpSIS.Compile

end

/-! ## Solutions.U6_tb -/
section

/-! # Corollary 6.16, part 74: running times of `Update`, `Verify`, `Output` and `Initialize`

The final scheme `scheme2` is `scheme` with `Update := uZ` and `Output := oZ`. -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6P PPADSIS.SubexpSIS.Parse
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile

/-! ### From polynomial time to time bounds -/

theorem tbo_mono {ι : Type} {code out : ι → List Bool} {T T' : ι → ℕ} (h : TimeBoundedOn code out T)
    (hle : ∀ a, T a ≤ T' a) : TimeBoundedOn code out T' := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun a => ⟨{ toEvalsTo := (hM a).some.toEvalsTo, steps_le_m := (hM a).some.steps_le_m.trans (hle a) }⟩⟩

theorem tbo_of_poly {ι : Type} {code out : ι → List Bool} {M : List Bool → List Bool} (hM : Poly M)
    (hout : ∀ a, out a = M (code a)) :
    ∃ e, ∀ T : ι → ℕ, (∀ a, ((code a).length + 2) ^ e ≤ T a) → TimeBoundedOn code out T := by
  obtain ⟨tm⟩ := Reduction.ptc_of_poly hM
  obtain ⟨e, he⟩ := Compile.poly_bound tm.time
  refine ⟨e, fun T hT => ⟨tm.toTM2ComputableAux, fun a => ⟨?_⟩⟩⟩
  have h := tm.outputsFun (code a)
  rw [hout]
  exact { toEvalsTo := h.toEvalsTo, steps_le_m := h.steps_le_m.trans ((he _).trans (hT a)) }

/-- **A polynomial-time map on inputs of length `≤ c · X^k` runs in time `X^K`.** -/
theorem tbo_X {ι : Type} {code out : ι → List Bool} {M : List Bool → List Bool} (hM : Poly M)
    (hout : ∀ a, out a = M (code a)) {X : ι → ℕ} (hX : ∀ a, 2 ≤ X a) {c k : ℕ}
    (hlen : ∀ a, (code a).length + 2 ≤ c * X a ^ k) : ∃ K, TimeBoundedOn code out (fun a => X a ^ K) := by
  obtain ⟨e, he⟩ := tbo_of_poly hM hout
  refine ⟨(c + k) * e, he _ (fun a => ?_)⟩
  calc ((code a).length + 2) ^ e ≤ (X a ^ (c + k)) ^ e := Nat.pow_le_pow_left (pb_fin (hX a) (hlen a)) e
    _ = X a ^ ((c + k) * e) := by rw [← pow_mul]

/-! ### The final scheme -/

/-- **The uuSNARG of Corollary 6.16** with the word-level `Update` and `Output`. -/
noncomputable def scheme2 (a b : ℕ) : UUSNARG :=
  { scheme a b with
    update := fun crs pp st => uZ a b crs pp st
    output := fun crs pp st => oZ a b crs pp st }

theorem scheme2_verify (a b : ℕ) : (scheme2 a b).verify = (scheme a b).verify := rfl
theorem scheme2_preprocess (a b : ℕ) : (scheme2 a b).preprocess = (scheme a b).preprocess := rfl
theorem scheme2_setup (a b : ℕ) : (scheme2 a b).setup = (scheme a b).setup := rfl
theorem scheme2_init (a b : ℕ) : (scheme2 a b).init = (scheme a b).init := rfl
theorem scheme2_H (a b : ℕ) : (scheme2 a b).H = (scheme a b).H := rfl
theorem scheme2_update (a b : ℕ) : (scheme2 a b).update = fun crs pp st => uZ a b crs pp st := rfl
theorem scheme2_output (a b : ℕ) : (scheme2 a b).output = fun crs pp st => oZ a b crs pp st := rfl
theorem scheme2_adm (a b lam N : ℕ) (C : RTC) : (scheme2 a b).Admissible lam N C ↔ (scheme a b).Admissible lam N C :=
  Iff.rfl

/-! ### Word maps on coded inputs -/

def sndW (w : List Bool) : List Bool := w.drop (pLen w)

theorem sndW_c {α : Type} [Coding α] [Inhabited α] {w : α → List Bool} (hw : Poly w) : Poly (fun z => sndW (w z)) := by
  unfold sndW; exact drop_c hw (pLen_c hw)

def Mupd (a b : ℕ) (w : List Bool) : List Bool := uZ a b (pBits w) (pBits (sndW w)) (sndW (sndW w))
def Mout (a b : ℕ) (w : List Bool) : List Bool := UUSNARG.encOpt (oZ a b (pBits w) (pBits (sndW w)) (sndW (sndW w)))
def Mver (a b : ℕ) (w : List Bool) : List Bool :=
  [vZ a b (pBits w, pBits (sndW w), natVal (sndW (sndW w)), sndW (sndW (sndW w)))]

theorem Mupd_c (a b : ℕ) (hb : 1 ≤ b) : Poly (Mupd a b) := by
  have h1 : Poly (fun w : List Bool => sndW w) := sndW_c Poly.identity
  have h2 : Poly (fun w : List Bool => sndW (sndW w)) := sndW_c h1
  exact uZ_c a b hb (pBits_c Poly.identity) (pBits_c h1) h2

theorem Mout_c (a b : ℕ) (hb : 1 ≤ b) : Poly (Mout a b) := by
  have h1 : Poly (fun w : List Bool => sndW w) := sndW_c Poly.identity
  have h2 : Poly (fun w : List Bool => sndW (sndW w)) := sndW_c h1
  exact oZ_c a b hb (pBits_c Poly.identity) (pBits_c h1) h2

theorem Mver_c (a b : ℕ) (hb : 1 ≤ b) : Poly (Mver a b) := by
  have h1 : Poly (fun w : List Bool => sndW w) := sndW_c Poly.identity
  have h2 : Poly (fun w : List Bool => sndW (sndW w)) := sndW_c h1
  have h3 : Poly (fun w : List Bool => sndW (sndW (sndW w))) := sndW_c h2
  unfold Mver
  exact cons_c (Poly.comp (vZ_poly a b hb) (Poly.pair (pBits_c Poly.identity) (Poly.pair (pBits_c h1)
    (Poly.pair (natVal_c h2) h3)))) (const_c [])

theorem sndW_pair (x y : List Bool) : sndW (encPair x y) = y := drop_enc x y
theorem pBits_pair (x y : List Bool) : pBits (encPair x y) = x := pBits_enc x y

theorem encPair_len (x y : List Bool) : (encPair x y).length = 2 * x.length + 1 + y.length := by
  simp [encPair, encStr_len]

/-! ### Time bounds -/

section
variable {a b : ℕ}

theorem honest_len (hb : 1 ≤ b) : ∃ c k, ∀ x : ℕ × ℕ × RTC × List Bool, (scheme2 a b).Honest x →
    x.2.2.2.length + ((scheme2 a b).preprocess x.2.2.2 x.2.2.1).length + ℓS a b x.1 x.2.1 ≤
      c * (x.1 + x.2.1 + 2) ^ k := by
  obtain ⟨c, k, h⟩ := len_pb (a := a) hb
  exact ⟨c, k, fun x hx => h x.1 x.2.1 x.2.2.1 hx.1 x.2.2.2 hx.2⟩

/-- **`Update` runs in polynomial time** on honest contexts and states of length `ℓ`. -/
theorem upd_time (hb : 1 ≤ b) : ∃ K, TimeBoundedOn
    (ι := {y : (ℕ × ℕ × RTC × List Bool) × List Bool // (scheme2 a b).Honest y.1 ∧ y.2.length = ℓS a b y.1.1 y.1.2.1})
    (fun y => encPair y.1.1.2.2.2 (encPair ((scheme2 a b).preprocess y.1.1.2.2.2 y.1.1.2.2.1) y.1.2))
    (fun y => (scheme2 a b).update y.1.1.2.2.2 ((scheme2 a b).preprocess y.1.1.2.2.2 y.1.1.2.2.1) y.1.2)
    (fun y => (y.1.1.1 + y.1.1.2.1 + 2) ^ K) := by
  obtain ⟨c, k, hl⟩ := honest_len (a := a) hb
  refine tbo_X (Mupd_c a b hb) (fun y => ?_) (fun y => by omega) (c := 2 * c + 4) (k := k) (fun y => ?_)
  · simp only [Mupd, sndW_pair, pBits_pair, scheme2_update]
  · have h := hl y.1.1 y.2.1
    have hX : 1 ≤ (y.1.1.1 + y.1.1.2.1 + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    simp only [encPair_len, y.2.2]
    nlinarith

/-- **`Output` runs in polynomial time.** -/
theorem out_time (hb : 1 ≤ b) : ∃ K, TimeBoundedOn
    (ι := {y : (ℕ × ℕ × RTC × List Bool) × List Bool // (scheme2 a b).Honest y.1 ∧ y.2.length = ℓS a b y.1.1 y.1.2.1})
    (fun y => encPair y.1.1.2.2.2 (encPair ((scheme2 a b).preprocess y.1.1.2.2.2 y.1.1.2.2.1) y.1.2))
    (fun y => UUSNARG.encOpt ((scheme2 a b).output y.1.1.2.2.2 ((scheme2 a b).preprocess y.1.1.2.2.2 y.1.1.2.2.1) y.1.2))
    (fun y => (y.1.1.1 + y.1.1.2.1 + 2) ^ K) := by
  obtain ⟨c, k, hl⟩ := honest_len (a := a) hb
  refine tbo_X (Mout_c a b hb) (fun y => ?_) (fun y => by omega) (c := 2 * c + 4) (k := k) (fun y => ?_)
  · simp only [Mout, sndW_pair, pBits_pair, scheme2_output]
  · have h := hl y.1.1 y.2.1
    have hX : 1 ≤ (y.1.1.1 + y.1.1.2.1 + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    simp only [encPair_len, y.2.2]
    nlinarith

theorem size_le_of (t p : ℕ) (ht : t ≤ 2 ^ p) : Nat.size t ≤ p + 1 :=
  Nat.size_le.2 (lt_of_le_of_lt ht (Nat.pow_lt_pow_right (by norm_num) (by omega)))

/-- **`Verify` runs in polynomial time** on honest contexts, `t ≤ 2^p` and states of length `ℓ`. -/
theorem ver_time (hb : 1 ≤ b) : ∃ K, TimeBoundedOn
    (ι := {y : (ℕ × ℕ × RTC × List Bool) × ℕ × List Bool //
      (scheme2 a b).Honest y.1 ∧ y.2.1 ≤ 2 ^ y.1.2.2.1.p ∧ y.2.2.length = ℓS a b y.1.1 y.1.2.1})
    (fun y => encPair y.1.1.2.2.2 (encPair ((scheme2 a b).preprocess y.1.1.2.2.2 y.1.1.2.2.1)
      (encNat y.1.2.1 ++ y.1.2.2)))
    (fun y => [(scheme2 a b).verify y.1.1.2.2.2 ((scheme2 a b).preprocess y.1.1.2.2.2 y.1.1.2.2.1) y.1.2.1 y.1.2.2])
    (fun y => (y.1.1.1 + y.1.1.2.1 + 2) ^ K) := by
  obtain ⟨c, k, hl⟩ := honest_len (a := a) hb
  refine tbo_X (Mver_c a b hb) (fun y => ?_) (fun y => by omega) (c := 2 * c + 10) (k := k + 1) (fun y => ?_)
  · have hv := vZ_honest hb y.1.1.1 y.1.1.2.1 y.1.1.2.2.1 y.2.1.1 y.1.1.2.2.2 y.2.1.2 y.1.2.1 y.1.2.2
    have e1 : sndW (encNat y.1.2.1 ++ y.1.2.2) = y.1.2.2 := by
      unfold sndW; rw [encNat_eq]; exact drop_enc _ _
    simp only [Mver, sndW_pair, pBits_pair, e1, natVal_enc, scheme2_verify, scheme2_preprocess]
    rw [hv]
  · have h := hl y.1.1 y.2.1
    set X := y.1.1.1 + y.1.1.2.1 + 2
    have hX : 1 ≤ X ^ k := Nat.one_le_pow _ _ (by omega)
    have hp : y.1.1.2.2.1.p ≤ y.1.1.1 + 1 := by
      have := y.2.1.1.2.1; simp only [scheme2, scheme] at this; omega
    have hs := size_le_of _ _ y.2.2.1
    have hn : (encNat y.1.2.1).length ≤ 2 * (y.1.1.1 + 2) + 1 := by
      have : (encNat y.1.2.1).length = 2 * Nat.size y.1.2.1 + 1 := by
        simp [encNat, List.length_flatMap, Nat.size_eq_bits_len]; ring
      omega
    have hXk : X ^ (k + 1) = X ^ k * X := pow_succ _ _
    simp only [encPair_len, List.length_append, y.2.2.2]
    have hX2 : 2 ≤ X := by omega
    have hlx : y.1.1.1 + 2 ≤ X := by omega
    nlinarith

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_hok -/
section

/-! # Corollary 6.16, part 39: the height bound -/

namespace PPADSIS.SubexpSIS.U6

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse

theorem hok_poly : Poly (fun s : List Bool => true :: s.tail) :=
  cons_c (const_c true) Poly.list_tail

theorem scheme_heightOK (a b : ℕ) : (scheme a b).HeightOK := by
  refine ⟨⟨1, fun lam => ?_⟩, fun lam => le_max_right _ _, ⟨_, Reduction.ptc_of_poly hok_poly, fun lam => ?_⟩⟩
  · simp only [scheme, pow_one]; omega
  · simp only [scheme, unary]
    rcases Nat.eq_zero_or_pos lam with rfl | h
    · rfl
    · rw [max_eq_left h, List.tail_replicate, ← List.replicate_succ, Nat.sub_add_cancel h]

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_fin1 -/
section

/-! # Corollary 6.16, part 75: `Initialize` time, state lengths, completeness and height bound of `scheme2` -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6P PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Compile
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem pBits_len_le (w : List Bool) : (pBits w).length ≤ w.length + 1 := by
  simp only [pBits, List.length_map, List.length_range]; exact pCnt_le w

theorem crsLN_le (crs : List Bool) : (crsLN crs).1 + (crsLN crs).2 + 2 ≤ 2 * crs.length + 4 := by
  have h1 := pBits_len_le crs
  have h2 := pBits_len_le (crs.drop (pLen crs))
  simp only [List.length_drop] at h2
  simp only [crsLN]; omega

def Minit (a b : ℕ) (w : List Bool) : List Bool := List.replicate (ℓC a b (pBits w)) false

theorem Minit_c (a b : ℕ) (hb : 1 ≤ b) : Poly (Minit a b) := by
  obtain ⟨c, k, hl⟩ := ℓS_pb (a := a) hb
  have hW := rep_peval_c ((Polynomial.C 2 * Polynomial.X + Polynomial.C 6) ^ (c + k)) (Poly.identity (α := List Bool))
  unfold Minit
  refine repN_c false (ℓC_c a b (pBits_c Poly.identity)) hW (fun w => ?_)
  simp only [List.length_replicate, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, id]
  have h1 := pb_fin (by omega) (hl (crsLN (pBits w)).1 (crsLN (pBits w)).2)
  have h2 := crsLN_le (pBits w)
  have h3 := pBits_len_le w
  unfold ℓC
  exact h1.trans (Nat.pow_le_pow_left (by omega) _)

section
variable {a b : ℕ}

/-- **`Initialize` runs in polynomial time** on honest contexts. -/
theorem init_time (hb : 1 ≤ b) : ∃ K, TimeBoundedOn (ι := {x : ℕ × ℕ × RTC × List Bool // (scheme2 a b).Honest x})
    (fun x => encPair x.1.2.2.2 ((scheme2 a b).preprocess x.1.2.2.2 x.1.2.2.1))
    (fun x => (scheme2 a b).init x.1.2.2.2 ((scheme2 a b).preprocess x.1.2.2.2 x.1.2.2.1))
    (fun x => (x.1.1 + x.1.2.1 + 2) ^ K) := by
  obtain ⟨c, k, hl⟩ := honest_len (a := a) hb
  refine tbo_X (Minit_c a b hb) (fun x => ?_) (fun x => by omega) (c := 2 * c + 4) (k := k) (fun x => ?_)
  · simp only [Minit, pBits_pair, scheme2_init, scheme]; rfl
  · have h := hl x.1 x.2
    have hX : 1 ≤ (x.1.1 + x.1.2.1 + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    simp only [encPair_len]
    nlinarith

theorem uZ_len (crs pp st : List Bool) : (uZ a b crs pp st).length = st.length := by
  unfold uZ
  split_ifs with h
  · unfold updGZ
    split_ifs
    · simp only [List.length_take, List.length_append, List.length_replicate]; omega
    · rfl
  · rfl

theorem init_len (lam N : ℕ) (crs pp : List Bool) (hs : (scheme a b).setup.InSupport (lam, N) crs) :
    ((scheme2 a b).init crs pp).length = ℓS a b lam N := by
  rw [scheme2_init]; simp only [scheme, List.length_replicate, crsLN_support lam N crs hs]

/-- The honest state after `t` updates of `scheme2`. -/
theorem canon2_eq (hb : 1 ≤ b) (lam N : ℕ) (C : RTC) (hC : (scheme a b).Admissible lam N C) (crs : List Bool)
    (hs : (scheme a b).setup.InSupport (lam, N) crs) (t : ℕ) (ht : t ≤ 2 ^ C.p) :
    (scheme2 a b).canon crs ((scheme2 a b).preprocess crs C) t =
      encS (dS a b lam N) (wS a b lam N) C (ℓS a b lam N) t
        (slotsH (dS a b lam N) (crsW a b crs) (crsV a b crs) C t) := by
  induction t with
  | zero =>
    have := canon_eq hb lam N C hC crs hs 0 (Nat.zero_le _)
    simp only [UUSNARG.canon, Function.iterate_zero, id] at this ⊢
    rw [scheme2_init, scheme2_preprocess]; exact this
  | succ t ih =>
    rw [UUSNARG.canon, Function.iterate_succ_apply', ← UUSNARG.canon, ih (by omega), scheme2_update,
      scheme2_preprocess]
    exact uZ_honest hb lam N C hC crs hs t (by omega)

/-- **Completeness of `scheme2`.** -/
theorem scheme2_complete (hb : 1 ≤ b) : (scheme2 a b).Complete := by
  intro lam N C hC t ht crs hs
  have hc := scheme_complete (a := a) hb lam N C hC t ht crs hs
  rw [canon_eq hb lam N C hC crs hs t ht, canon_eq hb lam N C hC crs hs _ le_rfl] at hc
  rw [canon2_eq hb lam N C hC crs hs t ht, canon2_eq hb lam N C hC crs hs _ le_rfl, scheme2_verify, scheme2_output,
    scheme2_preprocess]
  exact ⟨hc.1, oZ_honest hb lam N C hC crs hs⟩

theorem scheme2_heightOK : (scheme2 a b).HeightOK := scheme_heightOK a b

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_pre1 -/
section

/-! # Corollary 6.16, part 76: the table folds of `Preprocess` are polynomial-time -/

namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile Finset
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6

theorem E5_le (d : ℕ) : E5 d ≤ (d + 2) ^ 8 := by
  unfold E5
  calc d * d * d * d * d * d ≤ (d + 2) * (d + 2) * (d + 2) * (d + 2) * (d + 2) * (d + 2) := by gcongr <;> omega
    _ = (d + 2) ^ 6 := by ring
    _ ≤ (d + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)

section
variable {α : Type} [Coding α]

theorem E5_c {dd : α → ℕ} (hdd : Poly dd) : Poly (fun z => E5 (dd z)) := by
  unfold E5; exact mul_c (mul_c (mul_c (mul_c (mul_c hdd hdd) hdd) hdd) hdd) hdd

/-- Reading a flat table back is polynomial-time. -/
theorem pt_unflat3 {dd : α → ℕ} (hdd : Poly dd) {T : α → List ℤ} (hT : Poly T) :
    PT3 (fun z => unflat3 (dd z) (T z)) := by
  unfold PT3 PM unflat3
  have hz : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.1) := Poly.comp Poly.fst Poly.fst
  have hd : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => dd y.1.1) := Poly.comp hdd hz
  have hr : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.2.1) := Poly.comp Poly.fst (Poly.comp Poly.snd Poly.fst)
  have hμ : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.2.2.1) :=
    Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst))
  have hν : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.2.2.2) :=
    Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst))
  have hρ : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.2.1) := Poly.comp Poly.fst Poly.snd
  have hj : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => y.2.2) := Poly.comp Poly.snd Poly.snd
  have hidx : Poly (fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => idx5 (dd y.1.1) y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2.1 y.2.2) := by
    unfold idx5
    exact add_c (mul_c (add_c (mul_c (add_c (mul_c (add_c (mul_c hr hd) hμ) hd) hν) hd) hρ) hd) hj
  exact Poly.ite_prop (and_c (Poly.nat_lt_comp hr (mul_c hd hd)) (and_c (Poly.nat_lt_comp hμ hd)
    (and_c (Poly.nat_lt_comp hν hd) (and_c (Poly.nat_lt_comp hρ hd) (Poly.nat_lt_comp hj hd)))))
    (lgetD_c 0 (Poly.comp hT hz) hidx) (const_c 0)

/-- Flattening a table family is polynomial-time. -/
theorem poly_flat3 [Inhabited α] {dd : α → ℕ} {L : α → List Unit} (hS : SzOK dd L) {F : α → ℕ → ℕ → ℕ → Mat}
    (hF : PT3 F) : Poly (fun z => flat3 (dd z) (F z)) := by
  unfold flat3
  have hd : Poly (fun y : α × ℕ => dd y.1) := Poly.comp hS.hd Poly.fst
  have hk : Poly (fun y : α × ℕ => y.2) := Poly.snd
  have hg : Poly (fun y : α × ℕ => ((y.1, y.2 / dd y.1 / dd y.1 / dd y.1 / dd y.1, y.2 / dd y.1 / dd y.1 / dd y.1 % dd y.1,
      y.2 / dd y.1 / dd y.1 % dd y.1), y.2 / dd y.1 % dd y.1, y.2 % dd y.1)) :=
    Poly.pair (Poly.pair Poly.fst (Poly.pair (div_c (div_c (div_c (div_c hk hd) hd) hd) hd)
      (Poly.pair (mod_c (div_c (div_c (div_c hk hd) hd) hd) hd) (mod_c (div_c (div_c hk hd) hd) hd))))
      (Poly.pair (mod_c (div_c hk hd) hd) (mod_c hk hd))
  have hFg := Poly.comp (f := fun y : (α × ℕ × ℕ × ℕ) × ℕ × ℕ => F y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2.1 y.2.2) hF hg
  exact Poly.list_map (f := fun z k => F z (k / dd z / dd z / dd z / dd z) (k / dd z / dd z / dd z % dd z)
      (k / dd z / dd z % dd z) (k / dd z % dd z) (k % dd z)) hFg
    (range_bd_c (E5_c hS.hd) hS.hL (fun z => (E5_le _).trans (hS.hb z)))

end

/-! ### The digest fold -/

section
variable {α : Type} [Coding α] [Inhabited α] {dd : α → ℕ} {L : α → List Unit} (hS : SzOK dd L)
  {W V : α → Mat} (hW : PM W) (hV : PM V) {B : α → ℕ} (hB : Poly B)
include hS hW hV hB

/-- **The digest fold is polynomial-time** (with the level count bounded by the witness). -/
theorem poly_qFold {a : α → ℕ} (ha : Poly a) (ha1 : ∀ z, a z ≤ 1) {ts : α → List Term} (hts : Poly ts)
    {m : α → ℕ} (hm : Poly m) (hmL : ∀ z, m z ≤ (L z).length) :
    Poly (fun z => qFold (dd z) (W z) (V z) (B z) (a z) (tauOf (ts z)) (ts z).length (m z)) := by
  unfold qFold
  have hp1 : Poly (fun p : α × (List ℤ × ℕ) => p.1) := Poly.fst
  have hS' := hS.lift hp1
  have hT : Poly (fun p : α × (List ℤ × ℕ) => p.2.1) := Poly.comp Poly.fst Poly.snd
  have hop := poly_flat3 hS' (pt_dmergeQ hS' (pm_comp hW hp1) (pm_comp hV hp1) (pt_unflat3 hS'.hd hT))
  exact fold_clamp_c (op := fun z T (_ : ℕ) => flat3 (dd z) (dmergeQ (dd z) (W z) (V z) (unflat3 (dd z) T))) hop
    (range_bd_c hm hS.hL hmL) (poly_flat3 hS (pt_baseQ hS hW hV ha ha1 hts)) (E5_c hS.hd) hB hS.hL
    (fun z => (E5_le _).trans (hS.hb z))

end

/-! ### The commitment-table fold -/

section
variable {α : Type} [Coding α]

theorem EU_c {dd p : α → ℕ} (hdd : Poly dd) (hp : Poly p) : Poly (fun z => EU (dd z) (p z)) := by
  unfold EU; exact mul_c (mul_c (mul_c (const_c 2) (add_c hp (const_c 1))) hdd) hdd

theorem pt_cuRd (s : ℕ) {dd p : α → ℕ} (hdd : Poly dd) (hp : Poly p) {T : α → List ℤ} (hT : Poly T) :
    PT1 (fun z => cuRd (dd z) (p z) s (T z)) := by
  unfold PT1 PM cuRd
  have hz : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.1.1) := Poly.comp Poly.fst Poly.fst
  have hd : Poly (fun y : (α × ℕ) × ℕ × ℕ => dd y.1.1) := Poly.comp hdd hz
  have hP : Poly (fun y : (α × ℕ) × ℕ × ℕ => p y.1.1) := Poly.comp hp hz
  have hc : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.1.2) := Poly.comp Poly.snd Poly.fst
  have hi : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.2.1) := Poly.comp Poly.fst Poly.snd
  have hj : Poly (fun y : (α × ℕ) × ℕ × ℕ => y.2.2) := Poly.comp Poly.snd Poly.snd
  have hidx : Poly (fun y : (α × ℕ) × ℕ × ℕ => cuIdx (dd y.1.1) (p y.1.1) s y.1.2 y.2.1 y.2.2) := by
    unfold cuIdx
    exact add_c (mul_c (add_c (mul_c (add_c (mul_c (const_c s) (add_c hP (const_c 1))) hc) hd) hi) hd) hj
  exact Poly.ite_prop (and_c (Poly.nat_lt_comp hc (add_c hP (const_c 1))) (and_c (Poly.nat_lt_comp hi hd)
    (Poly.nat_lt_comp hj hd))) (lgetD_c 0 (Poly.comp hT hz) hidx) (const_c 0)

theorem poly_cuFlat [Inhabited α] {dd p : α → ℕ} (hdd : Poly dd) (hp : Poly p) {U P : α → ℕ → Mat}
    (hU : PT1 U) (hP : PT1 P) {Wt : α → List Unit} (hWt : Poly Wt) (hEW : ∀ z, EU (dd z) (p z) ≤ (Wt z).length) :
    Poly (fun z => cuFlat (dd z) (p z) (U z) (P z)) := by
  unfold cuFlat
  have hd : Poly (fun y : α × ℕ => dd y.1) := Poly.comp hdd Poly.fst
  have hP1 : Poly (fun y : α × ℕ => p y.1 + 1) := add_c (Poly.comp hp Poly.fst) (const_c 1)
  have hk : Poly (fun y : α × ℕ => y.2) := Poly.snd
  have hc : Poly (fun y : α × ℕ => y.2 / dd y.1 / dd y.1 % (p y.1 + 1)) := mod_c (div_c (div_c hk hd) hd) hP1
  have hi : Poly (fun y : α × ℕ => y.2 / dd y.1 % dd y.1) := mod_c (div_c hk hd) hd
  have hj : Poly (fun y : α × ℕ => y.2 % dd y.1) := mod_c hk hd
  have hUg : Poly (fun y : α × ℕ => U y.1 (y.2 / dd y.1 / dd y.1 % (p y.1 + 1)) (y.2 / dd y.1 % dd y.1) (y.2 % dd y.1)) :=
    Poly.comp (f := fun w : (α × ℕ) × ℕ × ℕ => U w.1.1 w.1.2 w.2.1 w.2.2) hU
      (Poly.pair (Poly.pair Poly.fst hc) (Poly.pair hi hj))
  have hPg : Poly (fun y : α × ℕ => P y.1 (y.2 / dd y.1 / dd y.1 % (p y.1 + 1)) (y.2 / dd y.1 % dd y.1) (y.2 % dd y.1)) :=
    Poly.comp (f := fun w : (α × ℕ) × ℕ × ℕ => P w.1.1 w.1.2 w.2.1 w.2.2) hP
      (Poly.pair (Poly.pair Poly.fst hc) (Poly.pair hi hj))
  exact Poly.list_map (f := fun z k => if k / dd z / dd z / (p z + 1) = 0 then
      U z (k / dd z / dd z % (p z + 1)) (k / dd z % dd z) (k % dd z)
    else P z (k / dd z / dd z % (p z + 1)) (k / dd z % dd z) (k % dd z))
    (Poly.ite_prop (Poly.nat_eq_comp (div_c (div_c (div_c hk hd) hd) hP1) (const_c 0)) hUg hPg)
    (range_bd_c (EU_c hdd hp) hWt hEW)

end

section
variable {α : Type} [Coding α] [Inhabited α] {dd : α → ℕ} {L : α → List Unit} (hS : SzOK dd L)
  {W : α → Mat} (hW : PM W) {B p : α → ℕ} (hB : Poly B) (hp : Poly p) {Wt : α → List Unit} (hWt : Poly Wt)
  (hEW : ∀ z, EU (dd z) (p z) ≤ (Wt z).length)
include hS hW hB hp hWt hEW

/-- **The commitment-table fold is polynomial-time.** -/
theorem poly_cuFold {h : α → ℕ} (hh : Poly h) (hhL : ∀ z, h z ≤ (L z).length) :
    Poly (fun z => cuFold (dd z) (p z) (W z) (B z) (h z)) := by
  unfold cuFold
  -- the step context `q = (z, (T, l))`
  have hq1 : Poly (fun q : α × (List ℤ × ℕ) => q.1) := Poly.fst
  have hSq := hS.lift hq1
  have hWq : PM (fun q : α × (List ℤ × ℕ) => W q.1) := pm_comp hW hq1
  have hpq : Poly (fun q : α × (List ℤ × ℕ) => p q.1) := Poly.comp hp hq1
  have hT : Poly (fun q : α × (List ℤ × ℕ) => q.2.1) := Poly.comp Poly.fst Poly.snd
  have hl : Poly (fun q : α × (List ℤ × ℕ) => q.2.2) := Poly.comp Poly.snd Poly.snd
  -- the table context `y = (q, c)`
  have hy1 : Poly (fun y : (α × (List ℤ × ℕ)) × ℕ => y.1) := Poly.fst
  have hSy := hSq.lift hy1
  have hWy : PM (fun y : (α × (List ℤ × ℕ)) × ℕ => W y.1.1) := pm_comp hWq hy1
  have hR0 : PM (fun y : (α × (List ℤ × ℕ)) × ℕ => cuRd (dd y.1.1) (p y.1.1) 0 y.1.2.1 y.2) :=
    pt_cuRd 0 hSq.hd hpq hT
  have hR1 : PM (fun y : (α × (List ℤ × ℕ)) × ℕ => cuRd (dd y.1.1) (p y.1.1) 1 y.1.2.1 y.2) :=
    pt_cuRd 1 hSq.hd hpq hT
  have hU : PT1 (fun q : α × (List ℤ × ℕ) => fun c =>
      node (dd q.1) (W q.1) (cuRd (dd q.1) (p q.1) 0 q.2.1 c) (cuRd (dd q.1) (p q.1) 0 q.2.1 c)) :=
    pm_node hSy.hd hSy.hL hSy.hb hWy hR0 hR0
  have hP : PT1 (fun q : α × (List ℤ × ℕ) => fun c =>
      if p q.1 - c = q.2.2 then node (dd q.1) (W q.1) 0 (cuRd (dd q.1) (p q.1) 0 q.2.1 c)
      else node (dd q.1) (W q.1) (cuRd (dd q.1) (p q.1) 1 q.2.1 c) (cuRd (dd q.1) (p q.1) 1 q.2.1 c)) := by
    have hn0 : PM (fun y : (α × (List ℤ × ℕ)) × ℕ => node (dd y.1.1) (W y.1.1) 0 (cuRd (dd y.1.1) (p y.1.1) 0 y.1.2.1 y.2)) :=
      pm_node hSy.hd hSy.hL hSy.hb hWy pm_zero hR0
    have hn1 : PM (fun y : (α × (List ℤ × ℕ)) × ℕ => node (dd y.1.1) (W y.1.1) (cuRd (dd y.1.1) (p y.1.1) 1 y.1.2.1 y.2)
        (cuRd (dd y.1.1) (p y.1.1) 1 y.1.2.1 y.2)) := pm_node hSy.hd hSy.hL hSy.hb hWy hR1 hR1
    have hpw : Poly (fun w : ((α × (List ℤ × ℕ)) × ℕ) × ℕ × ℕ => p w.1.1.1) :=
      Poly.comp hp (Poly.comp Poly.fst (Poly.comp Poly.fst Poly.fst))
    have hlw : Poly (fun w : ((α × (List ℤ × ℕ)) × ℕ) × ℕ × ℕ => w.1.1.2.2) :=
      Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.fst Poly.fst))
    have hcw : Poly (fun w : ((α × (List ℤ × ℕ)) × ℕ) × ℕ × ℕ => w.1.2) := Poly.comp Poly.snd Poly.fst
    have hite := Poly.ite_prop (Poly.nat_eq_comp (sub_c hpw hcw) hlw) hn0 hn1
    unfold PT1 PM
    simp only [ite_apply]
    exact hite
  have hop := poly_cuFlat hSq.hd hpq hU hP (Poly.comp hWt hq1) (fun q => hEW q.1)
  have hz1 : Poly (fun y : α × ℕ => y.1) := Poly.fst
  have hSz := hS.lift hz1
  have hU0 : PT1 (fun z => fun c => bcom (dd z) (W z) (unit c)) :=
    pm_bcom hSz.hd hSz.hL hSz.hb (pm_comp hW hz1) (pv_unit Poly.snd)
  have hP0 : PT1 (fun (_ : α) (_ : ℕ) => (0 : Mat)) := pm_zero
  exact fold_clamp_c (op := fun z T l => cuFlat (dd z) (p z)
      (fun c => node (dd z) (W z) (cuRd (dd z) (p z) 0 T c) (cuRd (dd z) (p z) 0 T c))
      (fun c => if p z - c = l then node (dd z) (W z) 0 (cuRd (dd z) (p z) 0 T c)
        else node (dd z) (W z) (cuRd (dd z) (p z) 1 T c) (cuRd (dd z) (p z) 1 T c))) hop
    (range_bd_c hh hS.hL hhL) (poly_cuFlat hS.hd hp hU0 hP0 hWt hEW) (EU_c hS.hd hp) hB hWt hEW

end

end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.U6_pre2 -/
section

/-! # Corollary 6.16, part 77: the word-level `Preprocess` -/

namespace PPADSIS.SubexpSIS.U6

open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.U6P

section
variable (a b : ℕ)

/-- The circuit parsed from its code `cw`, clamped to `p ≤ λ + 1`. -/
def rrP (crs cw : List Bool) : RR := rrC crs (encStr cw)

/-- The number of step slots per height, with the size clamped by `N`. -/
def SSZ (crs cw : List Bool) : ℕ := ((rrP crs cw).1 + 1) * (min (sizeR (rrP crs cw)) (crsLN crs).2 + 2)

def qStepZ (crs cw : List Bool) (h i : ℕ) : List ℤ :=
  if i < (lvC (dC a b crs) (rrP crs cw) h).length then
    qFold (dC a b crs) (crsW a b crs) (crsV a b crs) (BC a b crs) ((lvC (dC a b crs) (rrP crs cw) h).getD i dSM).1.1
      (tauOf ((lvC (dC a b crs) (rrP crs cw) h).getD i dSM).1.2)
      ((lvC (dC a b crs) (rrP crs cw) h).getD i dSM).1.2.length ((lvC (dC a b crs) (rrP crs cw) h).getD i dSM).2
  else List.replicate (E5 (dC a b crs)) 0

def qTabZ (crs cw : List Bool) : List ℤ :=
  (List.range (((rrP crs cw).1 + 1) * SSZ crs cw)).flatMap
    (fun q => qStepZ a b crs cw (q / SSZ crs cw) (q % SSZ crs cw))

def cTabZ (crs cw : List Bool) : List ℤ :=
  (List.range ((rrP crs cw).1 + 1)).flatMap (fun h => cuFold (dC a b crs) (rrP crs cw).1 (crsW a b crs) (BC a b crs) h)

/-- **The word-level `Preprocess`.** -/
def preZ (crs cw : List Bool) : List Bool := encStr cw ++ entsBits (wC a b crs) (qTabZ a b crs cw ++ cTabZ a b crs cw)

end

theorem levsMR_a1 (L : ℕ) (rr : RR) (h i : ℕ) : ((levsMR L rr h).getD i dSM).1.1 ≤ 1 := by
  rw [List.getD_eq_getElem?_getD]
  rcases hx : (levsMR L rr h)[i]? with _ | x
  · simp
  · have hm := List.mem_of_getElem? hx
    simp only [Option.getD_some]
    unfold levsMR at hm
    simp only [List.mem_flatMap, List.mem_map] at hm
    obtain ⟨k, -, s, hs, rfl⟩ := hm
    unfold levR at hs
    split_ifs at hs
    · simp only [List.mem_map] at hs; obtain ⟨l, -, rfl⟩ := hs; simp
    · simp only [List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨l, -, rfl⟩ <;> simp

theorem levsMR_m (L : ℕ) (rr : RR) (h i : ℕ) : ((levsMR L rr h).getD i dSM).2 ≤ h := by
  rw [List.getD_eq_getElem?_getD]
  rcases hx : (levsMR L rr h)[i]? with _ | x
  · simp
  · have hm := List.mem_of_getElem? hx
    simp only [Option.getD_some]
    unfold levsMR at hm
    simp only [List.mem_flatMap, List.mem_map] at hm
    obtain ⟨k, -, s, -, rfl⟩ := hm
    simp

section
variable {a b : ℕ}

theorem lamN_le_dS (hb : 1 ≤ b) (lam N : ℕ) : lam + N + 3 ≤ dS a b lam N := by
  have h1 := tP_ge (a := a) (b := b) (lam + 1) N
  have h2 : lam + 1 + N + 2 ≤ (lam + 1 + N + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  rw [dS_eq']
  calc lam + N + 3 ≤ tP a b (lam + 1) N := by omega
    _ ≤ tP a b (lam + 1) N ^ (a + b) := Nat.le_self_pow (by omega) _
    _ ≤ _ := by omega

theorem lamN_le_dC (hb : 1 ≤ b) (crs : List Bool) : (crsLN crs).1 + (crsLN crs).2 + 3 ≤ dC a b crs :=
  lamN_le_dS hb _ _

theorem rrP_p_le (hb : 1 ≤ b) (crs cw : List Bool) : (rrP crs cw).1 + 2 ≤ dC a b crs := by
  have h1 := rrC_p crs (encStr cw)
  have h2 := lamN_le_dC (a := a) hb crs
  unfold rrP; omega

theorem d8_le (crs : List Bool) : (dC a b crs + 2) ^ 8 ≤ (witE a b 8 crs).length := witE_len a b 8 crs

theorem SSZ_bd (hb : 1 ≤ b) (crs cw : List Bool) :
    ((rrP crs cw).1 + 1) * SSZ crs cw ≤ (witE a b 8 crs).length := by
  have hp := rrP_p_le (a := a) hb crs cw
  have hN := lamN_le_dC (a := a) hb crs
  set d := dC a b crs
  have hm : min (sizeR (rrP crs cw)) (crsLN crs).2 + 2 ≤ d := by have := min_le_right (sizeR (rrP crs cw)) (crsLN crs).2; omega
  unfold SSZ
  refine le_trans ?_ (d8_le crs)
  calc ((rrP crs cw).1 + 1) * (((rrP crs cw).1 + 1) * (min (sizeR (rrP crs cw)) (crsLN crs).2 + 2)) ≤ d * (d * d) := by
        gcongr <;> omega
    _ ≤ (d + 2) * ((d + 2) * (d + 2)) := by gcongr <;> omega
    _ = (d + 2) ^ 3 := by ring
    _ ≤ (d + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem EU_bd (hb : 1 ≤ b) (crs cw : List Bool) : EU (dC a b crs) (rrP crs cw).1 ≤ (witE a b 8 crs).length := by
  have hp := rrP_p_le (a := a) hb crs cw
  set d := dC a b crs
  unfold EU
  refine le_trans ?_ (d8_le crs)
  calc 2 * ((rrP crs cw).1 + 1) * d * d ≤ (d + 2) * (d + 2) * (d + 2) * (d + 2) := by gcongr <;> omega
    _ = (d + 2) ^ 4 := by ring
    _ ≤ (d + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem E5_bd (crs : List Bool) : E5 (dC a b crs) ≤ (witE a b 8 crs).length := (E5_le _).trans (d8_le crs)

theorem lvC_m (crs cw : List Bool) (h i : ℕ) :
    ((lvC (dC a b crs) (rrP crs cw) h).getD i dSM).2 ≤ (rrP crs cw).1 := by
  unfold lvC; exact (levsMR_m _ _ _ _).trans (min_le_right _ _)

/-! ### On honest contexts -/

theorem rrP_honest (lam N : ℕ) (C : RTC) (hC : (scheme a b).Admissible lam N C) (crs : List Bool)
    (hs : (scheme a b).setup.InSupport (lam, N) crs) : rrP crs C.enc = rRep C := by
  have hLN := crsLN_support lam N crs hs
  have hp : C.p ≤ lam + 1 := by have := hC.2.1; simp only [scheme] at this; omega
  have hrr : parseR C.enc = rRep C := by have := parseR_enc C []; rwa [List.append_nil] at this
  have hpb : pBits (encStr C.enc) = C.enc := by have := pBits_enc C.enc []; rwa [List.append_nil] at this
  unfold rrP rrC; rw [hpb, hrr, hLN, if_pos (by simp only [rRep]; exact hp)]

theorem sizeR_rRep (d : ℕ) (C : RTC) (hC : C.WF) (hL : C.size + 2 ≤ L0 d) : sizeR (rRep C) = C.size :=
  congrArg CD.sz (cdR_rRep C hC hL)

/-- **The word-level `Preprocess` on honest contexts.** -/
theorem preZ_honest (hb : 1 ≤ b) (lam N : ℕ) (C : RTC) (hC : (scheme a b).Admissible lam N C) (crs : List Bool)
    (hs : (scheme a b).setup.InSupport (lam, N) crs) :
    preZ a b crs C.enc = (scheme a b).preprocess crs C := by
  obtain ⟨hLN, hd, -, -, -, hWF, hL, -⟩ := ctx_facts hb lam N C hC crs hs
  have hR := rrP_honest lam N C hC crs hs
  have hdC : dC a b crs = dS a b lam N := by unfold dC; rw [hLN]
  have hBC : BC a b crs = BS a b lam N := by unfold BC; rw [hLN]
  have hwC : wC a b crs = wS a b lam N := by unfold wC; rw [hLN]
  have hsz : sizeR (rRep C) = C.size := sizeR_rRep (dS a b lam N) C hWF hL
  have hN : C.size ≤ N := hC.2.2
  have hSS : SSZ crs C.enc = SS C := by
    unfold SSZ SS; rw [hR, hsz, hLN, min_eq_left hN]; rfl
  have hp1 : (rRep C).1 = C.p := rfl
  have hlv : ∀ h ≤ C.p, lvC (dS a b lam N) (rRep C) h = levsM (dS a b lam N) C h := by
    intro h hh
    unfold lvC; rw [hp1, min_eq_left hh]; exact levsMR_eq _ C hWF hL h hh
  have hSpos : 0 < SS C := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hq : qTabZ a b crs C.enc = qTab (dS a b lam N) (crsW a b crs) (crsV a b crs) (BS a b lam N) C := by
    unfold qTabZ qTab
    rw [hSS, hR, hp1, List.flatMap_def]
    apply congrArg List.flatten
    refine List.map_congr_left (fun q hq => ?_)
    have hq' : q / SS C ≤ C.p := by
      rw [List.mem_range] at hq
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hSpos).2 hq)
    unfold qStepZ qStep
    rw [hR, hdC, hBC, hlv _ hq']
  have hc : cTabZ a b crs C.enc = cTab (dS a b lam N) (crsW a b crs) (BS a b lam N) C := by
    unfold cTabZ cTab
    rw [hR, hp1, hdC, hBC, List.flatMap_def]
  simp only [preZ, scheme, ppTab, hq, hc, hwC, hLN]

end

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.C3_R1poly -/
section

/-! # `R1` is polynomial-time on descriptions -/

namespace PPADSIS.SubexpSIS.Reduction
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Line
open PPADSIS.SubexpSIS.Concrete

/-- The description of `hw N T C`, computed from that of `C`. -/
def hwE (N : ℕ) (T ce : List Bool) : List Bool :=
  encNat N ++ encNat (T.length + natVal (ce.drop (pLen ce))) ++ T.flatMap (fun b => [false, false, b]) ++
    ce.drop (pLen ce + pLen (ce.drop (pLen ce)))


def v0of (w : List Bool) : List Bool := (parseI w).2.2.2.2
def Tof (w : List Bool) : List Bool := (encStr w).reverse
def uN (v : List Bool) : List Unit := (uV v).tail
def uNT (w : List Bool) : List Unit := uN (v0of w) ++ (Tof w).map (fun _ => ())




/-! ### Polynomial time -/

section S
variable {α : Type} [Coding α] [Inhabited α]

theorem encStr_c {x : α → List Bool} (hx : Poly x) : Poly (fun a => encStr (x a)) := by
  unfold encStr
  refine app_c (Poly.list_flatMap (f := fun (_ : α) (b : Bool) => [true, b]) ?_ hx) (const_c _)
  exact cons_c (const_c true) (cons_c Poly.snd (const_c []))


end S


attribute [local irreducible] v0of Tof uN uNT hwE




end PPADSIS.SubexpSIS.Reduction

end

/-! ## Solutions.U6_pre3 -/
section

/-! Polynomial time for the word preprocessor. -/
namespace PPADSIS.SubexpSIS.U6P

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.U6

section
variable {α : Type} [Coding α] [Inhabited α] {crs cw : α → List Bool}
  (hc : Poly crs) (hw : Poly cw)

include hc hw

theorem rrP_c : Poly (fun z => rrP (crs z) (cw z)) :=
  rrC_c hc (Reduction.encStr_c hw)

theorem SSZ_c : Poly (fun z => SSZ (crs z) (cw z)) :=
  mul_c (add_c (Poly.comp Poly.fst (rrP_c hc hw)) (const_c 1))
    (add_c (min_c (sizeR_c (rrP_c hc hw)) (N_c hc)) (const_c 2))

variable (a b : ℕ) (hb : 1 ≤ b)

omit hc hw in
include hb in
private theorem p_le_wit (crs cw : List Bool) :
    (rrP crs cw).1 + 1 ≤ (witE a b 8 crs).length := by
  have hp := rrP_p_le (a := a) hb crs cw
  exact le_trans (by omega : _ ≤ dC a b crs + 2)
    ((Nat.le_self_pow (by decide : 8 ≠ 0) _).trans (d8_le crs))

include hb

theorem qStepZ_c {h i : α → ℕ} (hh : Poly h) (hi : Poly i) :
    Poly (fun z => qStepZ a b (crs z) (cw z) (h z) (i z)) := by
  have hl := lvZ_c a b hb hc (Reduction.encStr_c hw) hh
  have hs := lgetD_c dSM hl hi
  have hS : SzOK (fun z => dC a b (crs z)) (fun z => witE a b 8 (crs z)) :=
    ⟨dC_c a b hc, witE_c a b 8 hc, fun z => d8_le _⟩
  unfold qStepZ
  refine Poly.ite_prop (Poly.nat_lt_comp hi (len_c hl)) ?_
    (repN_c (0 : ℤ) (E5_c hS.hd) hS.hL (fun z => E5_bd _))
  apply poly_qFold hS (pm_crsW a b hc) (pm_crsV a b hc) (BC_c a b hc)
    (Poly.comp Poly.fst (Poly.comp Poly.fst hs)) (fun z => levsMR_a1 _ _ _ _)
    (Poly.comp Poly.snd (Poly.comp Poly.fst hs)) (Poly.comp Poly.snd hs)
  intro z
  exact (lvC_m (a := a) (b := b) (crs z) (cw z) (h z) (i z)).trans
    ((Nat.le_succ _).trans (p_le_wit a b hb _ _))

theorem qTabZ_c : Poly (fun z => qTabZ a b (crs z) (cw z)) := by
  have hss : Poly (fun y : α × ℕ => SSZ (crs y.1) (cw y.1)) := SSZ_c (Poly.comp hc Poly.fst) (Poly.comp hw Poly.fst)
  exact Poly.list_flatMap (f := fun z q => qStepZ a b (crs z) (cw z) (q / SSZ (crs z) (cw z)) (q % SSZ (crs z) (cw z)))
    (qStepZ_c (Poly.comp hc Poly.fst) (Poly.comp hw Poly.fst) a b hb (div_c Poly.snd hss) (mod_c Poly.snd hss))
    (range_bd_c (mul_c (add_c (Poly.comp Poly.fst (rrP_c hc hw)) (const_c 1)) (SSZ_c hc hw))
      (witE_c a b 8 hc) (fun z => SSZ_bd hb _ _))

theorem cTabZ_c : Poly (fun z => cTabZ a b (crs z) (cw z)) := by
  let p := fun z => (rrP (crs z) (cw z)).1
  have hp : Poly p := Poly.comp Poly.fst (rrP_c hc hw)
  have hc' : Poly (fun y : α × ℕ => crs y.1) := Poly.comp hc Poly.fst
  have hp' : Poly (fun y : α × ℕ => p y.1) := Poly.comp hp Poly.fst
  have hS : SzOK (fun y : α × ℕ => dC a b (crs y.1)) (fun y => witE a b 8 (crs y.1)) :=
    ⟨dC_c a b hc', witE_c a b 8 hc', fun y => d8_le _⟩
  have hfold := poly_cuFold hS (pm_crsW a b hc') (BC_c a b hc') hp' hS.hL
    (fun y => EU_bd hb (crs y.1) (cw y.1)) (min_c Poly.snd hp')
    (fun y => (min_le_right _ _).trans ((Nat.le_succ _).trans (p_le_wit a b hb (crs y.1) (cw y.1))))
  have he (z : α) : cTabZ a b (crs z) (cw z) = (List.range (p z + 1)).flatMap
      (fun h => cuFold (dC a b (crs z)) (p z) (crsW a b (crs z)) (BC a b (crs z)) (min h (p z))) := by
    unfold cTabZ
    simp only [List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro h hh
    rw [List.mem_range] at hh
    rw [min_eq_left (by change h ≤ (rrP (crs z) (cw z)).1; omega)]
  simp_rw [he]
  exact Poly.list_flatMap (f := fun z h => cuFold (dC a b (crs z)) (p z) (crsW a b (crs z)) (BC a b (crs z)) (min h (p z))) hfold
    (range_bd_c (add_c hp (const_c 1)) (witE_c a b 8 hc) (fun z => p_le_wit a b hb _ _))

theorem preZ_c : Poly (fun z => preZ a b (crs z) (cw z)) :=
  app_c (Reduction.encStr_c hw) (entsBits_c a b hc (app_c (qTabZ_c hc hw a b hb) (cTabZ_c hc hw a b hb)))

end
end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.GC_enc -/
section

/-! # Compiling arbitrary `FinTM2` machines: allowed symbols and cell encoding -/

namespace PPADSIS.SubexpSIS.GC
open Turing CircuitLowerBound.Tab Classical PPADSIS.SubexpSIS.Compile

/-! ### Symbols a statement can push -/

def PS {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, Γ k)) ∪ PS q
  | .peek _ _ q => PS q
  | .pop _ _ q => PS q
  | .load _ q => PS q
  | .branch _ q₁ q₂ => PS q₁ ∪ PS q₂
  | .goto _ => ∅
  | .halt => ∅

theorem PS_finite {K : Type} {Γ : K → Type} {Λ σ : Type} [Finite σ] :
    ∀ q : TM2.Stmt Γ Λ σ, (PS q).Finite
  | .push k f q => (Set.finite_range _).union (PS_finite q)
  | .peek _ _ q => PS_finite q
  | .pop _ _ q => PS_finite q
  | .load _ q => PS_finite q
  | .branch _ q₁ q₂ => (PS_finite q₁).union (PS_finite q₂)
  | .goto _ => Set.finite_empty
  | .halt => Set.finite_empty

section A
variable (N : TM2ComputableAux Bool Bool)

/-- The symbols that can ever be on a stack: pushed ones and input symbols. -/
def Allowed : Set (Σ k, N.tm.Γ k) :=
  (⋃ l, PS (N.tm.m l)) ∪ Set.range (fun a : N.tm.Γ N.tm.k₀ => (⟨N.tm.k₀, a⟩ : Σ k, N.tm.Γ k))

theorem allowed_finite : (Allowed N).Finite := by
  have := N.tm.ΛFin; have := N.tm.σFin; have := N.tm.Γk₀Fin
  exact (Set.finite_iUnion (fun l => PS_finite (N.tm.m l))).union (Set.finite_range _)

/-- The allowed symbols of stack `k`. -/
def Sym (k : N.tm.K) : Type := {a : N.tm.Γ k // (⟨k, a⟩ : Σ k, N.tm.Γ k) ∈ Allowed N}

instance (k : N.tm.K) : Finite (Sym N k) := by
  unfold Sym
  have : ((fun a : N.tm.Γ k => (⟨k, a⟩ : Σ k, N.tm.Γ k)) ⁻¹' Allowed N).Finite :=
    (allowed_finite N).preimage (fun a _ b _ h => by simpa using h)
  exact this.to_subtype

noncomputable instance (k : N.tm.K) : Fintype (Sym N k) := Fintype.ofFinite _







end A


/-! ### Bit positions of a configuration -/

section E
variable (N : TM2ComputableAux Bool Bool) (H : ℕ)



variable {N H}












end E

end PPADSIS.SubexpSIS.GC

end

/-! ## Solutions.GA_bounds -/
section

/-! # Length bounds for the replay adversary -/

namespace PPADSIS.SubexpSIS.Replay
open Turing CircuitLowerBound.Tab PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.GC

/-! ### Descriptions of admissible circuits are short -/

theorem encNat_len (a : ℕ) : (encNat a).length = 2 * Nat.size a + 1 := by
  simp [encNat, List.length_flatMap, Nat.size_eq_bits_len]; ring







/-! ### Outputs of a time-bounded machine are short -/



/-! ### The common reference string is short -/


/-! ### Canonical states have the scheme's state length -/


end PPADSIS.SubexpSIS.Replay

end

/-! ## Solutions.Compile_uniform -/
section

namespace PPADSIS.SubexpSIS.Compile
open PPADSIS.SubexpSIS

/-! ### Relabelling wires -/

def Gate.relab (ρ : ℕ → ℕ) : Gate → Gate
  | .const b => .const b
  | .not i => .not (ρ i)
  | .and i j => .and (ρ i) (ρ j)
  | .or i j => .or (ρ i) (ρ j)















end PPADSIS.SubexpSIS.Compile

end

/-! ## Solutions.GC_comp -/
section

/-! # Composing circuits by relabelling -/

namespace PPADSIS.SubexpSIS.GC
open PPADSIS.SubexpSIS.Compile

/-- Wire map for attaching a circuit with `b` inputs on wires `ws` after `L` existing wires. -/
def attMap (ws : List ℕ) (b L : ℕ) (i : ℕ) : ℕ := if i < b then ws.getD i 0 else i - b + L

theorem value_relab (g : Gate) (k : ℕ) (hg : g.WF k) (ρ : ℕ → ℕ) (W V : List Bool)
    (h : ∀ i < k, W.getD (ρ i) false = V.getD i false) : (Gate.relab ρ g).value W = g.value V := by
  cases g with
  | const b => rfl
  | not i => simp only [Gate.relab, Gate.value]; rw [h i hg]
  | and i j => simp only [Gate.relab, Gate.value]; rw [h i hg.1, h j hg.2]
  | or i j => simp only [Gate.relab, Gate.value]; rw [h i hg.1, h j hg.2]

theorem run_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = run gs x ++ [g.value (run gs x)] := by
  rw [run_append]; rfl

theorem attach_run (b : ℕ) (ws : List ℕ) (W : List Bool) (hws : ws.length = b) (hlt : ∀ w ∈ ws, w < W.length) :
    ∀ gs : List Gate, GWF gs b →
      run (gs.map (Gate.relab (attMap ws b W.length))) W = W ++ (run gs (ws.map (fun w => W.getD w false))).drop b := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil => intro _; simp [run_nil, hws]
  | append_singleton gs g ih =>
    intro hw
    have hw' : GWF gs b := fun k hk => by
      have := hw k (by simp; omega); rwa [List.getElem_append_left hk] at this
    have hg : g.WF (b + gs.length) := by
      have := hw gs.length (by simp); simpa using this
    set v := ws.map (fun w => W.getD w false) with hv
    have hvl : v.length = b := by simp [hv, hws]
    have hrl : (run gs v).length = b + gs.length := by rw [run_length, hvl]
    rw [List.map_append, List.map_singleton, run_snoc, ih hw', run_snoc]
    rw [List.drop_append_of_le_length (by omega), List.append_assoc]
    congr 2
    congr 1
    apply value_relab g _ hg
    intro i hi
    unfold attMap
    split_ifs with hib
    · have hwi : ws.getD i 0 < W.length := hlt _ (by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
      rw [getD_append_lt hwi, run_getD_lt _ _ (by omega)]
      simp [hv, List.getD_eq_getElem?_getD, List.getElem?_map, hws, hib, List.getElem?_eq_getElem (show i < ws.length by omega)]
    · have hr : (run gs v).drop b = (run gs v).drop b := rfl
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_drop,
        show b + (i - b + W.length - W.length) = i by omega, ← List.getD_eq_getElem?_getD]

/-- Make every output its own gate (`or o o`), so outputs never name inputs. -/
def fresh (B : Circuit) : Circuit :=
  ⟨B.nIn, B.gates ++ B.outs.map (fun o => Gate.or o o), (List.range B.outs.length).map (fun j => B.nIn + B.gates.length + j)⟩

theorem fresh_spec (B : Circuit) (hB : B.WF) :
    (fresh B).WF ∧ (fresh B).nIn = B.nIn ∧ (fresh B).outs.length = B.outs.length ∧
    (fresh B).gates.length = B.gates.length + B.outs.length ∧
    (∀ o ∈ (fresh B).outs, B.nIn ≤ o) ∧ ∀ x, x.length = B.nIn → (fresh B).eval x = B.eval x := by
  obtain ⟨h1, h2, h3⟩ := hB
  refine ⟨⟨?_, ?_, ?_⟩, rfl, by simp [fresh], by simp [fresh], ?_, ?_⟩
  · intro k hk
    simp only [fresh, List.length_append, List.length_map] at hk ⊢
    by_cases hk1 : k < B.gates.length
    · rw [List.getElem_append_left hk1]; exact h1 k hk1
    · rw [List.getElem_append_right (by omega), List.getElem_map]
      have := h2 _ (List.getElem_mem (show k - B.gates.length < B.outs.length by omega))
      simp only [Gate.WF]; omega
  · intro o ho; simp [fresh] at ho; obtain ⟨j, hj, rfl⟩ := ho; simp [fresh]; omega
  · simp only [fresh]; exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
  · intro o ho; simp [fresh] at ho; obtain ⟨j, hj, rfl⟩ := ho; omega
  · intro x hx
    rw [eval_eq_run, eval_eq_run]
    simp only [fresh]
    rw [run_append]
    set W := run B.gates x
    have hW : W.length = B.nIn + B.gates.length := by rw [run_length, hx]
    have key : ∀ (os : List ℕ), (∀ o ∈ os, o < W.length) → ∀ (W' : List Bool), W.length ≤ W'.length →
        (∀ i < W.length, W'.getD i false = W.getD i false) →
        run (os.map (fun o => Gate.or o o)) W' = W' ++ os.map (fun o => W.getD o false) := by
      intro os
      induction os with
      | nil => intros; simp [run_nil]
      | cons o os ih =>
        intro hos W' hl hW'
        simp only [List.map_cons, run_cons, Gate.value, Bool.or_self]
        rw [ih (fun o' h => hos o' (by simp [h])) _ (by simp; omega) (fun i hi => by
          rw [getD_append_lt (by omega)]; exact hW' i hi)]
        rw [hW' o (hos o (by simp))]; simp
    rw [key B.outs (fun o ho => by rw [hW]; exact h2 o ho) W le_rfl (fun _ _ => rfl)]
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range] at hj1 ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), show B.nIn + B.gates.length + j - W.length = j by omega]
    simp [hj1]


/-- Attach `B` to `A`, reading `B`'s inputs from the wires `ws` of `A`; the outputs are `A`'s
(if `keep`) followed by `B`'s. -/
def attach (keep : Bool) (A B : Circuit) (ws : List ℕ) : Circuit :=
  ⟨A.nIn, A.gates ++ (fresh B).gates.map (Gate.relab (attMap ws B.nIn (A.nIn + A.gates.length))),
    (if keep then A.outs else []) ++ (fresh B).outs.map (attMap ws B.nIn (A.nIn + A.gates.length))⟩

theorem attach_spec (keep : Bool) (A B : Circuit) (ws : List ℕ) (hA : A.WF) (hB : B.WF)
    (hws : ws.length = B.nIn) (hlt : ∀ w ∈ ws, w < A.nIn + A.gates.length) :
    (attach keep A B ws).WF ∧ (attach keep A B ws).nIn = A.nIn ∧
    (attach keep A B ws).outs.length = (if keep then A.outs.length else 0) + B.outs.length ∧
    (attach keep A B ws).size = A.size + B.gates.length + B.outs.length ∧
    ∀ x, x.length = A.nIn → (attach keep A B ws).eval x =
      (if keep then A.eval x else []) ++ B.eval (ws.map (fun w => (run A.gates x).getD w false)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fresh_spec B hB
  obtain ⟨a1, a2, a3⟩ := hA
  obtain ⟨g1, g2, g3⟩ := f1
  generalize hL : A.nIn + A.gates.length = L at hlt
  generalize hρ : attMap ws B.nIn L = ρ
  have hdef : attach keep A B ws = ⟨A.nIn, A.gates ++ (fresh B).gates.map (Gate.relab ρ),
      (if keep then A.outs else []) ++ (fresh B).outs.map ρ⟩ := by rw [← hρ, ← hL]; rfl
  rw [hdef]
  have hgw : GWF (fresh B).gates B.nIn := fun k hk => by rw [← f2]; exact g1 k hk
  have hρo : ∀ o ∈ (fresh B).outs, ρ o = o - B.nIn + L := fun o ho => by
    have := f5 o ho
    rw [← hρ]; simp only [attMap]; rw [if_neg (by omega)]
  have hρlt' : ∀ i, i < B.nIn → ρ i < L := fun i hi => by
    rw [← hρ]; simp only [attMap, if_pos hi]
    exact hlt _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  refine ⟨⟨?_, ?_, ?_⟩, rfl, ?_, ?_, ?_⟩
  · intro k hk
    have hk' : k < A.gates.length + (fresh B).gates.length := by simpa using hk
    show ((A.gates ++ (fresh B).gates.map (Gate.relab ρ))[k]'hk).WF (A.nIn + k)
    by_cases hk1 : k < A.gates.length
    · rw [List.getElem_append_left (by simpa using hk1)]; exact a1 k hk1
    · rw [List.getElem_append_right (by omega), List.getElem_map]
      have hwf := hgw (k - A.gates.length) (by omega)
      generalize (fresh B).gates[k - A.gates.length]'_ = g at hwf ⊢
      have hρlt : ∀ i < B.nIn + (k - A.gates.length), ρ i < A.nIn + k := by
        intro i hi
        by_cases h : i < B.nIn
        · have := hρlt' i h; omega
        · rw [← hρ]; simp only [attMap, if_neg h]; omega
      cases g with
      | const b => trivial
      | not i => exact hρlt i hwf
      | and i j => exact ⟨hρlt i hwf.1, hρlt j hwf.2⟩
      | or i j => exact ⟨hρlt i hwf.1, hρlt j hwf.2⟩
  · intro o ho
    simp only [List.mem_append, List.mem_map, List.length_append, List.length_map] at ho ⊢
    rcases ho with ho | ⟨o', ho', rfl⟩
    · split_ifs at ho with hk
      · have := a2 o ho; omega
      · simp at ho
    · rw [hρo o' ho']; have := g2 o' ho'; rw [f2] at this; have := f5 o' ho'; omega
  · rw [List.nodup_append]
    refine ⟨by split_ifs <;> simp [a3], ?_, ?_⟩
    · apply List.Nodup.map_on _ g3
      intro a ha b hb h
      rw [hρo a ha, hρo b hb] at h
      have := f5 a ha; have := f5 b hb; omega
    · intro a ha b hb
      split_ifs at ha with hk
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.1 hb
        have := a2 a ha; rw [hρo o' ho']; intro h; omega
      · simp at ha
  · split_ifs <;> simp [f3]
  · simp only [Circuit.size, List.length_append, List.length_map, f4]; ring
  · intro x hx
    rw [eval_eq_run, eval_eq_run]
    dsimp only
    have hW : (run A.gates x).length = L := by rw [run_length, hx, hL]
    have hr := attach_run B.nIn ws (run A.gates x) hws (fun w hw => by rw [hW]; exact hlt w hw) (fresh B).gates hgw
    rw [hW, hρ] at hr
    rw [run_append, hr, List.map_append]
    congr 1
    · split_ifs
      · apply List.map_congr_left; intro o ho
        exact getD_append_lt (by rw [hW]; have := a2 o ho; omega)
      · rfl
    · rw [← f6 _ (by simp [hws]), eval_eq_run, List.map_map]
      apply List.map_congr_left; intro o ho
      simp only [Function.comp]
      rw [hρo o ho]
      have h5 := f5 o ho
      have hlo : o < B.nIn + (fresh B).gates.length := by have := g2 o ho; rwa [f2] at this
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_drop,
        show B.nIn + (o - B.nIn + L - (run A.gates x).length) = o by omega, ← List.getD_eq_getElem?_getD]

end PPADSIS.SubexpSIS.GC

end

/-! ## Solutions.SP_correct -/
section

/-! # Correctness of the computable SIS witness predicate: parsing -/

namespace PPADSIS.SubexpSIS.SisP
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Replay PPADSIS.SubexpSIS.Concrete







theorem ofFn_range {α : Type} (n : ℕ) (f : Fin n → α) (g : ℕ → α) (h : ∀ i (hi : i < n), f ⟨i, hi⟩ = g i) :
    List.ofFn f = (List.range n).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact h i (by simpa using h1)












end PPADSIS.SubexpSIS.SisP

end

/-! ## Solutions.SP_param -/
section

/-! # The puzzle parameters, computably -/

namespace PPADSIS.SubexpSIS.SisP






/-! ### `n̂, m̂, q̂` for `e = a / b` -/

section E
variable (a b : ℕ)


variable {a b}



theorem e_eq (e : ℚ) (he : 0 < e) : ((e : ℝ)) = ((e.num.toNat : ℕ) : ℝ) / (e.den : ℝ) := by
  have hn : 0 < e.num := Rat.num_pos.2 he
  rw [Rat.cast_def]
  congr 1
  have : (e.num.toNat : ℤ) = e.num := Int.toNat_of_nonneg hn.le
  exact_mod_cast this.symm





end E

end PPADSIS.SubexpSIS.SisP

end

/-! ## Solutions.SP_samp -/
section

/-! # The SIS puzzle sampler, computably -/

namespace PPADSIS.SubexpSIS.SisP
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Replay PPADSIS.SubexpSIS.Concrete
open PPADSIS.SubexpSIS.Reduction


section S
variable (a b : ℕ)



variable {a b}


end S

/-! ### Bounds on the parameters -/

section B
variable {a b : ℕ}





end B


/-! ### Bounded ranges -/



section U
variable (a b : ℕ)


variable {a b}






end U


section V
variable {a b : ℕ}




end V


/-! ### Polynomial time of the sampler -/

section P
variable (a b : ℕ)
variable {α : Type} [Coding α] [Inhabited α]






end P


section P2
variable (a b : ℕ)
variable {α : Type} [Coding α] [Inhabited α]










end P2


/-! ### `D_sis` is PPT -/


theorem e_split (e : ℚ) (he₀ : 0 < e) (he₁ : e ≤ 1) :
    ∃ a b : ℕ, 0 < b ∧ a ≤ b ∧ (e : ℝ) = (a : ℝ) / b := by
  refine ⟨e.num.toNat, e.den, e.den_pos, ?_, e_eq e he₀⟩
  have hn : 0 < e.num := Rat.num_pos.2 he₀
  have : e.num ≤ e.den := by
    have h1 : (e.num : ℚ) = e * e.den := (Rat.mul_den_eq_num e).symm
    have h2 : e * e.den ≤ 1 * e.den := mul_le_mul_of_nonneg_right he₁ (by positivity)
    have h3 : (e.num : ℚ) ≤ (e.den : ℚ) := by rw [h1]; simpa using h2
    exact_mod_cast h3
  omega



/-! ### Syntax bounds -/




end PPADSIS.SubexpSIS.SisP

end

/-! ## Solutions.SP_unif -/
section

/-! # The sampled matrix is uniform -/

namespace PPADSIS.SubexpSIS.SisP
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Replay PPADSIS.SubexpSIS.Concrete

theorem sum_split (L R : ℕ) (f : (Fin (L + R) → Bool) → ℝ) :
    ∑ c, f c = ∑ a : Fin L → Bool, ∑ b : Fin R → Bool, f (Fin.append a b) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv L R) _ _ (fun _ => rfl)).symm

/-- The coin blocks of a matrix with entries in `[0, 2^w)`. -/
def cblocks {n m q : ℕ} (w : ℕ) (M : Fin n → Fin m → Fin q) : List (List Bool) :=
  (List.ofFn fun i => List.ofFn fun j => bitsBE w (M i j).val).flatten

theorem cblocks_len {n m q : ℕ} (w : ℕ) (M : Fin n → Fin m → Fin q) : (cblocks w M).length = n * m := by
  simp [cblocks, List.length_flatten, Function.comp_def, List.sum_ofFn]

theorem cblocks_get {n m q : ℕ} (w : ℕ) (M : Fin n → Fin m → Fin q) (i : Fin n) (j : Fin m) :
    (cblocks w M)[i.val * m + j.val]'(by rw [cblocks_len]; nlinarith [i.2, j.2]) = bitsBE w (M i j).val := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have hk : ∀ k : Fin (n * m), k.val / m < n := fun k => (Nat.div_lt_iff_lt_mul hm).2 k.2
  let f : Fin (n * m) → List Bool := fun k => bitsBE w (M ⟨k.val / m, hk k⟩ ⟨k.val % m, Nat.mod_lt _ hm⟩).val
  have hb : cblocks w M = List.ofFn f := by
    rw [List.ofFn_mul]; unfold cblocks
    congr 1; congr 1; funext i; congr 1; funext j'
    simp only [f]
    have h1 : (i.val * m + j'.val) / m = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j'.2, Nat.zero_add]
    have h2 : (i.val * m + j'.val) % m = j'.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j'.2]
    congr 3 <;> (apply Fin.ext; simp [h1, h2])
  simp only [hb, List.getElem_ofFn, f]
  have h1 : (i.val * m + j.val) / m = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, Nat.zero_add]
  have h2 : (i.val * m + j.val) % m = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  congr 3 <;> (apply Fin.ext; simp [h1, h2])

theorem cblocks_flat_len {n m q : ℕ} (w : ℕ) (M : Fin n → Fin m → Fin q) :
    (cblocks w M).flatten.length = n * m * w := by
  rw [List.length_flatten]
  have : ∀ b ∈ cblocks w M, b.length = w := by
    intro b hb
    simp only [cblocks, List.mem_flatten, List.mem_ofFn] at hb
    obtain ⟨l, ⟨i', rfl⟩, hb⟩ := hb
    simp only [List.mem_ofFn] at hb
    obtain ⟨j', rfl⟩ := hb
    exact bitsBE_len _ _
  rw [List.map_congr_left this, List.map_const', List.sum_replicate, cblocks_len, smul_eq_mul]

theorem mat_of_cblocks {n m q w : ℕ} (hqw : q = 2 ^ w) (hq : 0 < q) (M : Fin n → Fin m → Fin q) (r : List Bool) :
    matOfCoins n m q w hq ((cblocks w M).flatten ++ r) = M := by
  funext i j
  apply Fin.ext
  have hw : ∀ b ∈ cblocks w M, b.length = w := by
    intro b hb
    simp only [cblocks, List.mem_flatten, List.mem_ofFn] at hb
    obtain ⟨l, ⟨i', rfl⟩, hb⟩ := hb
    simp only [List.mem_ofFn] at hb
    obtain ⟨j', rfl⟩ := hb
    exact bitsBE_len _ _
  have hk : i.val * m + j.val < (cblocks w M).length := by rw [cblocks_len]; nlinarith [i.2, j.2]
  have hlen : (i.val * m + j.val) * w + w ≤ (cblocks w M).flatten.length := by
    rw [cblocks_flat_len]
    have : i.val * m + j.val + 1 ≤ n * m := by nlinarith [i.2, j.2]
    nlinarith
  show valBE ((((cblocks w M).flatten ++ r).drop ((i.val * m + j.val) * w)).take w) % q = (M i j).val
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega),
    Parse.block_get w _ hw _ hk, cblocks_get, valBE_bitsBE, ← hqw, Nat.mod_mod, Nat.mod_eq_of_lt (M i j).2]

/-- **Uniformity**: averaging any function of the sampled matrix over the coins is averaging it over
all matrices. -/
theorem coin_uniform {n m q w N : ℕ} (hqw : q = 2 ^ w) (hq : 0 < q) (hN : n * m * w ≤ N)
    (G : (Fin n → Fin m → Fin q) → ℝ) :
    coinAvg N (fun c => G (matOfCoins n m q w hq (List.ofFn c))) = (∑ M, G M) / (q : ℝ) ^ (n * m) := by
  obtain ⟨R, rfl⟩ : ∃ R, N = n * m * w + R := ⟨N - n * m * w, by omega⟩
  unfold coinAvg
  rw [sum_split]
  have hinner : ∀ a : Fin (n * m * w) → Bool, ∑ b : Fin R → Bool,
      G (matOfCoins n m q w hq (List.ofFn (Fin.append a b))) = 2 ^ R * G (matOfCoins n m q w hq (List.ofFn a)) := by
    intro a
    have : ∀ b : Fin R → Bool, matOfCoins n m q w hq (List.ofFn (Fin.append a b)) = matOfCoins n m q w hq (List.ofFn a) := by
      intro b; rw [List.ofFn_fin_append]
      funext i j; apply Fin.ext
      show valBE (((List.ofFn a ++ List.ofFn b).drop ((i.val * m + j.val) * w)).take w) % q =
        valBE (((List.ofFn a).drop ((i.val * m + j.val) * w)).take w) % q
      have hlen : (i.val * m + j.val) * w + w ≤ (List.ofFn a).length := by
        rw [List.length_ofFn]
        have : i.val * m + j.val + 1 ≤ n * m := by nlinarith [i.2, j.2]
        nlinarith
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  simp only [hinner]
  rw [← Finset.mul_sum]
  have hbij : Function.Bijective (fun a : Fin (n * m * w) → Bool => matOfCoins n m q w hq (List.ofFn a)) := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun M => ?_, ?_⟩
    · have hl : ((cblocks w M).flatten).length = n * m * w := cblocks_flat_len w M
      refine ⟨fun k => (cblocks w M).flatten[k.val]'(by rw [hl]; exact k.2), ?_⟩
      simp only
      have : List.ofFn (fun k : Fin (n * m * w) => (cblocks w M).flatten[k.val]'(by rw [hl]; exact k.2)) =
          (cblocks w M).flatten ++ [] := by
        rw [List.append_nil]; apply List.ext_getElem (by simp [hl]); intro k h1 h2; simp
      rw [this, mat_of_cblocks hqw hq]
    · simp [Fintype.card_fun, hqw, ← pow_mul]; ring_nf
  rw [Fintype.sum_bijective _ hbij (fun a => G (matOfCoins n m q w hq (List.ofFn a))) G (fun _ => rfl)]
  have hq' : (q : ℝ) ^ (n * m) = 2 ^ (n * m * w) := by
    rw [hqw]; push_cast; rw [← pow_mul]; ring_nf
  rw [hq', pow_add]
  field_simp

end PPADSIS.SubexpSIS.SisP

end

/-! ## Solutions.SP_dec -/
section

/-! # Decoding an address into an SIS solution code -/

namespace PPADSIS.SubexpSIS.SisP
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Replay PPADSIS.SubexpSIS.Concrete



/-- The number of leading `1`s. -/
def lead (z : List Bool) : ℕ := (List.range (z.length + 1)).findIdx (fun k => !(z[k]?.getD false))

theorem lead_eq (m : ℕ) (y : List Bool) : lead (List.replicate m true ++ false :: y) = m := by
  unfold lead
  have hlen : m < (List.range ((List.replicate m true ++ false :: y).length + 1)).length := by simp
  rw [List.findIdx_eq hlen]
  refine ⟨by simp [List.getElem?_append_right], fun j hj => ?_⟩
  have hj' : j < m := by simpa using hj
  simp [List.getElem?_append_left (show j < (List.replicate m true).length by simpa using hj'),
    List.getElem?_replicate, hj']





section P
variable {α : Type} [Coding α] [Inhabited α]


theorem lead_c {z : α → List Bool} (hz : Poly z) : Poly (fun x => lead (z x)) := by
  unfold lead
  exact Poly.list_findIdx (f := fun x (k : ℕ) => !((z x)[k]?.getD false)) (by fun_prop) (range_succ_c hz)



end P


end PPADSIS.SubexpSIS.SisP

end

/-! ## Solutions.U6_succinct -/
section

/-! Setup, preprocessing time, and the common exponent for succinctness. -/
namespace PPADSIS.SubexpSIS.U6

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.U6P PPADSIS.SubexpSIS.Parse

def Mpre (a b : ℕ) (w : List Bool) := preZ a b (pBits w) (sndW w)

theorem pre_time {a b : ℕ} (hb : 1 ≤ b) : ∃ K, TimeBoundedOn
    (ι := {x : ℕ × ℕ × RTC × List Bool // (scheme2 a b).Honest x})
    (fun x => encPair x.1.2.2.2 x.1.2.2.1.enc)
    (fun x => (scheme2 a b).preprocess x.1.2.2.2 x.1.2.2.1)
    (fun x => (x.1.1 + x.1.2.1 + 2) ^ K) := by
  obtain ⟨c, k, hl⟩ := honest_len (a := a) hb
  have hp : Poly (Mpre a b) := preZ_c (pBits_c Poly.identity) (sndW_c Poly.identity) a b hb
  refine tbo_X hp (fun x => ?_) (fun x => by omega) (c := 2*c+3) (k := k) (fun x => ?_)
  · rw [Mpre, pBits_pair, sndW_pair, scheme2_preprocess]
    exact (preZ_honest hb _ _ _ x.2.1 _ x.2.2).symm
  · have h := hl x.1 x.2
    have he (crs : List Bool) (C : RTC) : C.enc.length ≤ ((scheme2 a b).preprocess crs C).length := by
      simp only [scheme2_preprocess, scheme, List.length_append, encStr_len]
      omega
    have hX : 1 ≤ (x.1.1 + x.1.2.1 + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [encPair_len]
    nlinarith [he x.1.2.2.2 x.1.2.2.1]

/-- Recover the two unary arguments from the delimited setup code and take the required coins. -/
def setupWord (a b : ℕ) (w : List Bool) : List Bool :=
  let input := pBits w
  let l := SisP.lead input
  let left := input.take l
  let right := input.drop (l + 1)
  encStr left ++ encStr right ++ (sndW w).take (KS a b l right.length)

theorem setupWord_c (a b : ℕ) : Poly (setupWord a b) := by
  have hi : Poly (fun w : List Bool => pBits w) := pBits_c Poly.identity
  have hl := SisP.lead_c hi
  have hr := drop_c hi (add_c hl (const_c 1))
  exact app_c (app_c (Reduction.encStr_c (take_c hi hl)) (Reduction.encStr_c hr))
    (take_c (sndW_c Poly.identity) (KS_c a b hl (len_c hr)))

theorem setup_ppt (a b : ℕ) : (scheme2 a b).setup.IsPPT := by
  refine ⟨setupWord a b, Reduction.ptc_of_poly (setupWord_c a b), ?_⟩
  rintro ⟨l, n⟩ coins _
  have hl : SisP.lead (setupCode (l,n)) = l := SisP.lead_eq l _
  have hx : (setupCode (l,n)).take l = unary l := by
    unfold setupCode
    simpa [unary] using (List.take_left (l₁ := unary l) (l₂ := false :: unary n))
  have hy : (setupCode (l,n)).drop (l+1) = unary n := by
    change (unary l ++ false :: unary n).drop (l+1) = _
    rw [List.drop_append]; simp [unary]
  simp only [setupWord, pBits_enc, show sndW (encStr (setupCode (l,n)) ++ coins) = coins from drop_enc _ _,
    hl, hx, hy, scheme2_setup, scheme, unary, List.length_replicate]

theorem scheme2_succinct {a b : ℕ} (hb : 1 ≤ b) : (scheme2 a b).Succinct := by
  obtain ⟨c,k, hlen⟩ := ℓS_pb (a := a) hb
  obtain ⟨kp, hp⟩ := pre_time (a := a) hb
  obtain ⟨ki, hi⟩ := init_time (a := a) hb
  obtain ⟨ku, hu⟩ := upd_time (a := a) hb
  obtain ⟨kv, hv⟩ := ver_time (a := a) hb
  obtain ⟨ko, ho⟩ := out_time (a := a) hb
  let K := c+k+kp+ki+ku+kv+ko
  have mono (x n : ℕ) (hn : n ≤ K) : (x+2)^n ≤ (x+2)^K := Nat.pow_le_pow_right (by omega) hn
  refine ⟨ℓS a b, K, fun l n => (pb_fin (by omega) (hlen l n)).trans (mono _ _ (by dsimp [K]; omega)),
    setup_ppt a b, ?_, tbo_mono hp (fun _ => mono _ _ (by dsimp [K]; omega)),
    tbo_mono hi (fun _ => mono _ _ (by dsimp [K]; omega)),
    tbo_mono hu (fun _ => mono _ _ (by dsimp [K]; omega)),
    tbo_mono hv (fun _ => mono _ _ (by dsimp [K]; omega)),
    tbo_mono ho (fun _ => mono _ _ (by dsimp [K]; omega))⟩
  intro x hx
  refine ⟨init_len _ _ _ _ hx.2, fun st hs => ?_⟩
  exact (uZ_len _ _ _).trans hs

theorem scheme2_isUUSNARG {a b : ℕ} (hb : 1 ≤ b) : (scheme2 a b).IsUUSNARG :=
  ⟨scheme2_heightOK, scheme2_complete hb, scheme2_succinct hb⟩

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_state_collision -/
section

/-! Read a collision directly from the two state words. -/
namespace PPADSIS.SubexpSIS.U6
open Finset PPADSIS.SubexpSIS

def slotValue (d w : ℕ) (C : RTC) (h : ℕ) (st : List Bool) :=
  (st.drop (offs d w C h+1)).take (C.width h)

theorem locate_state {d w : ℕ} {C : RTC} (hd : 0 < d) {W V : Mat} (hW : Sup d (mC d) W)
    (hV : Bin V) {B ℓ t : ℕ} {st st' : List Bool}
    (hv : verBits d w C W V B ℓ t st = true) (hv' : verBits d w C W V B ℓ t st' = true) (hne : st ≠ st') :
    ∃ h ≤ C.p,
      (let y := slotValue d w C h st
       let y' := slotValue d w C h st'
       y.length = C.width h ∧ y'.length = C.width h ∧ y ≠ y' ∧ bcom d W (ew y) = bcom d W (ew y')) ∨
      ∃ i < (levsM d C h).length, LayerCollision d W V B (gOf ((levsM d C h).getD i dSM))
        (πA d w C st h i) (πA d w C st' h i) := by
  obtain ⟨f1,t1,_,l1,v1⟩ := verBits_sound hd W V hW B ℓ t st hv
  obtain ⟨f2,t2,_,l2,v2⟩ := verBits_sound hd W V hW B ℓ t st' hv'
  have hs : ∃ h ≤ C.p, (decSlots d w C st).getD h none ≠ (decSlots d w C st').getD h none := by
    by_contra! hall
    apply hne
    refine dec_inj hd ℓ st st' f1 f2 (t1.trans t2.symm) ?_
    apply List.ext_getElem (l1.trans l2.symm)
    intro h h1 h2
    have he := hall h (by omega)
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at he
  obtain ⟨h,hh,hn⟩ := hs
  obtain ⟨s1,n1⟩ := v1 h hh
  obtain ⟨s2,n2⟩ := v2 h hh
  have hb : bit t h ≠ false := fun he => hn ((s1.2 he).trans (s2.2 he).symm)
  obtain ⟨P,hP⟩ := Option.ne_none_iff_exists'.mp (fun he => hb (s1.1 he))
  obtain ⟨P',hP'⟩ := Option.ne_none_iff_exists'.mp (fun he => hb (s2.1 he))
  obtain ⟨can,ok⟩ := n1 P hP
  obtain ⟨can',ok'⟩ := n2 P' hP'
  have hdiff : P ≠ P' := fun he => hn (by rw [hP,hP',he])
  rw [decSlots_getD _ _ hh] at hP hP'
  obtain ⟨hy,_,hr⟩ := decSlot_eq h st P hP
  obtain ⟨hy',_,hr'⟩ := decSlot_eq h st' P' hP'
  refine ⟨h,hh,?_⟩
  by_cases he : List.Forall₂ (EqP d) P.πs P'.πs
  · left
    have hnp : P.y ≠ P'.y := by
      intro heq
      apply hdiff
      obtain ⟨y,ps⟩ := P
      obtain ⟨y',ps'⟩ := P'
      exact congrArg₂ NP.mk heq (canon_eqP_eq _ _ _ can can' he)
    have hhcom := (chain_unique hd W V hV B _ _ _ _ _ _ ok.2 ok'.2).1 he
    simpa only [slotValue,← hy,← hy'] using And.intro ok.1 (And.intro ok'.1 (And.intro hnp hhcom))
  · right
    obtain ⟨i,hi,hc⟩ := locate_chain hd hW _ _ _ _ _ _ ok.2 ok'.2 he
    exact ⟨i,hi,by rwa [← hr i hi,← hr' i hi]⟩

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_vectors -/
section

/-! Explicit short vectors for the two matrix cases of the SIS reduction. -/
namespace PPADSIS.SubexpSIS.U6
open Finset PPADSIS.SubexpSIS

def ShortNull (d : ℕ) (M : Mat) (bound : ℕ) (v : Vec) : Prop :=
  (∃ k < mC d, v k ≠ 0) ∧ (∀ k, |v k| ≤ (bound : ℤ)) ∧
  ∀ i < d, ∑ k ∈ range (mC d), M i k * v k = 0

def projectVector (d : ℕ) (V : Mat) (v : Vec) (k : ℕ) : ℤ :=
  if k < mC d then ∑ j ∈ range (mC d), V (k % d) j * v (k / d * mC d + j) else 0

def blockVector (d : ℕ) (v : Vec) (l k : ℕ) : ℤ :=
  if k < mC d then v (l * mC d + k) else 0

theorem top_vectors {d B : ℕ} (hd : 0 < d) {W V : Mat} (hV : Bin V) {v : Vec}
    (htop : TopCollision d W V v) (hB : ∀ c, |v c| ≤ B) :
    ShortNull d W (mC d * B) (projectVector d V v) ∨
      ∃ l < L0 d, ShortNull d V (mC d * B) (blockVector d v l) := by
  obtain ⟨hne,h0⟩ := htop
  have hm := mC_pos hd
  -- w' = (I ⊗ V) v
  set w' : Vec := fun k => if k < mC d then ∑ k' ∈ range (mC d), V (k % d) k' * v ((k / d) * mC d + k') else 0 with hw'
  have e : ∀ ρ, ∑ c ∈ range (lB d), btop d W V ρ c * v c = ∑ k ∈ range (mC d), W ρ k * w' k := by
    intro ρ
    rw [lB_eq, sum_range_mul]
    conv_rhs => rw [mC_eq, sum_range_mul]
    refine sum_congr rfl (fun l hl => ?_)
    rw [mem_range] at hl
    simp only [btop, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl (fun ν hν => ?_)
    rw [mem_range] at hν
    have hlt : l * d + ν < mC d := by
      calc l * d + ν < l * d + d := by omega
        _ = (l + 1) * d := by ring
        _ ≤ L0 d * d := Nat.mul_le_mul_right _ hl
    simp only [hw', hlt, if_true, idx_mod hν, idx_div hν, mul_sum]
    refine sum_congr rfl (fun k' hk' => ?_)
    rw [mem_range] at hk'
    rw [idx_div hk', idx_mod hk']; ring
  have hW' : ∀ ρ < d, ∑ k ∈ range (mC d), W ρ k * w' k = 0 := fun ρ hρ => by rw [← e, h0 ρ hρ]
  by_cases hz : ∃ k < mC d, w' k ≠ 0
  · left
    refine ⟨hz,fun k => ?_,hW'⟩
    simp only [projectVector]; split_ifs
    · exact abs_sum_bin V hV _ _ B (fun k' => hB _) _
    · simp; positivity
  · push_neg at hz
    obtain ⟨c, hc, hvc⟩ := hne
    -- the block `l = c / m` of `v` is a kernel vector of `V`
    set l := c / mC d
    have hl : l < L0 d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
    right
    refine ⟨l,hl,⟨c % mC d, Nat.mod_lt _ hm, ?_⟩, fun k => ?_, ?_⟩
    · simp only [blockVector, Nat.mod_lt _ hm, if_true]; rwa [Nat.div_add_mod']
    · dsimp only [blockVector]; split_ifs
      · calc |v (l * mC d + k)| ≤ B := hB _
          _ ≤ ((mC d * B : ℕ) : ℤ) := by push_cast; nlinarith [abs_nonneg (v 0)]
      · simp; positivity
    · intro ρ hρ
      have := hz (l * d + ρ) (by
        calc l * d + ρ < l * d + d := by omega
          _ = (l + 1) * d := by ring
          _ ≤ L0 d * d := Nat.mul_le_mul_right _ hl)
      simp only [hw', show l * d + ρ < mC d by
        calc l * d + ρ < l * d + d := by omega
          _ = (l + 1) * d := by ring
          _ ≤ L0 d * d := Nat.mul_le_mul_right _ hl, if_true, idx_mod hρ, idx_div hρ] at this
      refine (sum_congr rfl (fun k hk => ?_)).trans this
      simp only [blockVector, mem_range.1 hk, if_true]

def valueVector (d : ℕ) (y y' : List Bool) (k : ℕ) : ℤ :=
  if k % d = 0 then ew y (k/d) - ew y' (k/d) else 0

theorem value_vector {d : ℕ} (hd : 0 < d) {W : Mat} {y y' : List Bool} (hl : y.length = y'.length)
    (hw : y.length < L0 d) (hne : y ≠ y') (hc : bcom d W (ew y) = bcom d W (ew y')) :
    ShortNull d W 1 (valueVector d y y') := by
  obtain ⟨l,hl',hn⟩ := ew_ne y y' hl hne
  refine ⟨⟨l*d,?_,?_⟩,?_,?_⟩
  · rw [mC_eq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hd
  · simpa [valueVector, Nat.mul_div_cancel _ hd] using sub_ne_zero.mpr hn
  · intro k
    simp only [valueVector, ew]
    split_ifs <;> norm_num
  · intro i _
    have h := congrFun (congrFun hc i) 0
    change (∑ k ∈ range (mC d), W i k * kI d (ew y) k 0) = ∑ k ∈ range (mC d), W i k * kI d (ew y') k 0 at h
    rw [← sub_eq_zero, ← sum_sub_distrib] at h
    convert h using 1
    apply sum_congr rfl
    intro k _
    simp only [kI,valueVector]
    split_ifs <;> ring

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_extract -/
section

/-! Extraction from words. The offset is the position of the first entry in a column.
All three candidate vectors can be read without decoding the circuit or its tables. -/
namespace PPADSIS.SubexpSIS.U6
open Finset PPADSIS.SubexpSIS

def wordColumn (d w o : ℕ) (s s' : List Bool) (c : ℕ) : ℤ :=
  if c < lB d then accE w s (o+c*d*w) - accE w s' (o+c*d*w) else 0

private def columnStart (d w : ℕ) (C : RTC) (h i : ℕ) (t : Bool) (r μ ν k j : ℕ) :=
  let g := gOf ((levsM d C h).getD i dSM)
  let base := if t then ((r*d+μ)*d+ν)*rowsG d g*d else nT d g+r*rowsG d g*d
  stepOff d w C h i + (base+(k*lB d)*d+j)*w

private theorem read_column {d w : ℕ} (C : RTC) (h i : ℕ) (t : Bool) (r μ ν k j c : ℕ)
    (hr : r < d*d) (hμ : μ < d) (hν : ν < d) (hk : k ≤ gOf ((levsM d C h).getD i dSM))
    (hj : j < d) (hc : c < lB d) (s : List Bool) :
    tableAt (πA d w C s h i) t r μ ν (k*lB d+c) j =
      accE w s (columnStart d w C h i t r μ ν k j + c*d*w) := by
  have hi' : k*lB d+c < rowsG d (gOf ((levsM d C h).getD i dSM)) := by
    unfold rowsG
    have := Nat.mul_le_mul_right (lB d) hk
    rw [Nat.add_mul]; omega
  cases t <;> simp only [πA, tableAt, columnStart, Bool.false_eq_true, if_false, if_true,
    hr,hμ,hν,hi',hj,and_self] <;> congr 1 <;> ring

/-- Choose between the output-value vector, the projected column, and a block of that column. -/
def candidate (d w : ℕ) (V : Mat) (s s' : List Bool) (kind o param : ℕ) : Vec :=
  if kind = 0 then valueVector d ((s.drop o).take param) ((s'.drop o).take param)
  else if kind = 1 then projectVector d V (wordColumn d w o s s')
  else blockVector d (wordColumn d w o s s') param

theorem extract_words {d w ℓ B t : ℕ} {C : RTC} {W V : Mat}
    (hd : 0 < d) (hW : Sup d (mC d) W) (hV : Bin V) (hB : 1 ≤ B)
    (hw : ∀ h ≤ C.p, C.width h < L0 d) {s s' : List Bool}
    (hv : verBits d w C W V B ℓ t s = true) (hv' : verBits d w C W V B ℓ t s' = true) (hne : s ≠ s') :
    ∃ kind < 3, ∃ o ≤ ℓ, ∃ param ≤ max ℓ (L0 d),
      ShortNull d (if kind = 2 then V else W) (mC d * (2*B)) (candidate d w V s s' kind o param) := by
  have slen {x : List Bool} (hx : verBits d w C W V B ℓ t x = true) : x.length = ℓ := by
    have hf := (verBits_sound hd W V hW B ℓ t x hx).1
    simp only [fmtOK,Bool.and_eq_true,decide_eq_true_eq] at hf
    exact hf.1.1.1
  obtain ⟨h,hh,hy | ⟨i,hi,useT,r,μ,ν,k,j,hr,hμ,hν,hk,hj,hcol,hbound⟩⟩ :=
    locate_state hd hW hV hv hv' hne
  · obtain ⟨hlen,hlen',hdiff,he⟩ := hy
    let o := offs d w C h+1
    have ho : o ≤ ℓ := by
      by_contra! hn
      have hs : s.length ≤ o := by rw [slen hv]; omega
      have hs' : s'.length ≤ o := by rw [slen hv']; omega
      exact hdiff (by simp [slotValue, ← show o = offs d w C h+1 from rfl, List.drop_eq_nil_of_le hs, List.drop_eq_nil_of_le hs'])
    have hh' : C.width h ≤ ℓ := by
      rw [← hlen]
      simp only [slotValue,List.length_take,List.length_drop]
      have := slen hv
      omega
    have hvv := value_vector hd (hlen.trans hlen'.symm) (hlen.trans_lt (hw h hh)) hdiff he
    refine ⟨0,by decide,o,ho,C.width h,hh'.trans (le_max_left ..),hvv.1,fun k => ?_,hvv.2.2⟩
    exact (hvv.2.1 k).trans (by exact_mod_cast (show 1 ≤ mC d*(2*B) from Nat.mul_pos (mC_pos hd) (by omega)))
  · let o := columnStart d w C h i useT r μ ν k j
    let v := fun c => (tableAt (πA d w C s h i) useT r μ ν - tableAt (πA d w C s' h i) useT r μ ν) (k*lB d+c) j
    have heq (c : ℕ) (hc : c < lB d) : wordColumn d w o s s' c = v c := by
      simp only [wordColumn,hc,if_true,v,Pi.sub_apply]
      rw [read_column _ _ _ _ _ _ _ _ _ _ hr hμ hν hk hj hc s,read_column _ _ _ _ _ _ _ _ _ _ hr hμ hν hk hj hc s']
    obtain ⟨c,hc,hn⟩ := hcol.1
    have hn' : wordColumn d w o s s' c ≠ 0 := heq c hc ▸ hn
    have ho : o ≤ ℓ := by
      by_contra! hh'
      have hs : s.length ≤ o+c*d*w := by rw [slen hv]; omega
      have hs' : s'.length ≤ o+c*d*w := by rw [slen hv']; omega
      exact hn' (by simp [wordColumn,hc,accE,List.drop_eq_nil_of_le hs,List.drop_eq_nil_of_le hs'])
    have ht : TopCollision d W V (wordColumn d w o s s') := by
      refine ⟨⟨c,hc,hn'⟩,fun row hrow => ?_⟩
      exact (sum_congr rfl (fun n hn => by rw [heq n (mem_range.mp hn)])).trans (hcol.2 row hrow)
    have hb (c : ℕ) : |wordColumn d w o s s' c| ≤ ((2*B : ℕ) : ℤ) := by
      by_cases hc : c < lB d
      · rw [heq c hc]; exact hbound c
      · simp [wordColumn,hc]
    rcases top_vectors hd hV ht hb with hproj | ⟨l,hl,hblock⟩
    · exact ⟨1,by decide,o,ho,0,Nat.zero_le _,hproj⟩
    · exact ⟨2,by decide,o,ho,l,hl.le.trans (le_max_right ..),hblock⟩

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_candidate_poly -/
section

/-! Polynomial-time evaluation and encoding of the candidate vectors. -/
namespace PPADSIS.SubexpSIS.U6
open PPADSIS.SubexpSIS

def vecCode (m : ℕ) (v : Vec) : List Bool := (List.range m).flatMap (fun j => encInt (v j))

theorem vecCode_eq (m : ℕ) (v : Vec) : vecCode m v = encIntVec (fun j : Fin m => v j) := by
  simp [encIntVec, vecCode, SisP.ofFn_range m (fun j => v j) v (fun _ _ => rfl), List.flatMap_map]

/-- Last two self-delimiting strings of a successful quadruple, given their common length. -/
def quadTail (n : ℕ) (y : List Bool) := y.drop (y.length - (4*n+2))

theorem quadTail_eq {n : ℕ} (C : RTC) (t : ℕ) (s s' : List Bool) (h : s.length = n) (h' : s'.length = n) :
    quadTail n (UUSNARG.encQuad C t s s') = encStr s ++ encStr s' := by
  unfold quadTail UUSNARG.encQuad
  simp only [List.length_append,encStr_len,h,h']
  rw [show C.enc.length + (encNat t).length + (2*n+1) + (2*n+1) - (4*n+2) = (C.enc ++ encNat t).length by
    simp only [List.length_append]; omega, List.append_assoc,List.drop_left]

end PPADSIS.SubexpSIS.U6

namespace PPADSIS.SubexpSIS.U6P
open Finset OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.U6 PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse

section
variable {α : Type} [Coding α] [Inhabited α]

theorem pv_project {dd : α → ℕ} {L : α → List Unit} (hS : SzOK dd L) {V : α → Mat} (hv : PM V)
    {v : α → Vec} (hvv : PV v) : PV (fun z => projectVector (dd z) (V z) (v z)) := by
  have hz : Poly (fun y : (α × ℕ) × ℕ => y.1.1) := Poly.comp Poly.fst Poly.fst
  have hk : Poly (fun y : (α × ℕ) × ℕ => y.1.2) := Poly.comp Poly.snd Poly.fst
  have hd := Poly.comp hS.hd hz
  have hm := mC_c hS.hd hS.hd hS.hd
  have hm' : Poly (fun y : α × ℕ => mC (dd y.1)) := mC_c (Poly.comp hS.hd Poly.fst) (Poly.comp hS.hd Poly.fst) (Poly.comp hS.hd Poly.fst)
  unfold PV projectVector
  refine Poly.ite_prop (Poly.nat_lt_comp Poly.snd hm') ?_ (const_c 0)
  exact sum_range_c (f := fun y : (α × ℕ) × ℕ => V y.1.1 (y.1.2 % dd y.1.1) y.2 *
      v y.1.1 ((y.1.2 / dd y.1.1) * mC (dd y.1.1) + y.2))
    (imul_c (pm_app hv hz (mod_c hk hd) Poly.snd)
      (pv_app hvv hz (add_c (mul_c (div_c hk hd) (mC_c hd hd hd)) Poly.snd)))
    hm' (Poly.comp hS.hL Poly.fst) (fun y => bnd_m hS.hd hS.hL hS.hb y.1)

set_option maxHeartbeats 1800000 in
theorem candidate_c (a b : ℕ) {crs s s' : α → List Bool} {kind o param : α → ℕ}
    (hc : Poly crs) (hs : Poly s) (hs' : Poly s') (ht : Poly kind) (ho : Poly o) (hp : Poly param) :
    PV (fun z => candidate (dC a b (crs z)) (wC a b (crs z)) (crsV a b (crs z)) (s z) (s' z) (kind z) (o z) (param z)) := by
  have hz : Poly (fun y : α × ℕ => y.1) := Poly.fst
  have hc' := Poly.comp hc hz
  have hd := dC_c a b hc'
  have hm := mC_c hd hd hd
  have hl : Poly (fun y : α × ℕ => lB (dC a b (crs y.1))) := mul_c (L0_c hd hd hd) hm
  have hoff := add_c (Poly.comp ho hz) (mul_c (mul_c (Poly.snd (α := α) (β := ℕ)) hd) (wC_c a b hc'))
  have hcol : PV (fun z => wordColumn (dC a b (crs z)) (wC a b (crs z)) (o z) (s z) (s' z)) :=
    Poly.ite_prop (Poly.nat_lt_comp Poly.snd hl)
      (isub_c (accE_c a b hc' (Poly.comp hs hz) hoff) (accE_c a b hc' (Poly.comp hs' hz) hoff)) (const_c 0)
  have hS : SzOK (fun z => dC a b (crs z)) (fun z => witE a b 8 (crs z)) :=
    ⟨dC_c a b hc,witE_c a b 8 hc,fun z => d8_le _⟩
  unfold PV candidate
  simp only [ite_apply]
  refine Poly.ite_prop (Poly.nat_eq_comp (Poly.comp ht hz) (const_c 0)) ?_
    (Poly.ite_prop (Poly.nat_eq_comp (Poly.comp ht hz) (const_c 1)) (pv_project hS (pm_crsV a b hc) hcol) ?_)
  · exact Poly.ite_prop (Poly.nat_eq_comp (mod_c Poly.snd hd) (const_c 0))
      (isub_c (pv_app (pv_ew (take_c (drop_c hs ho) hp)) hz (div_c Poly.snd hd))
        (pv_app (pv_ew (take_c (drop_c hs' ho) hp)) hz (div_c Poly.snd hd))) (const_c 0)
  · exact Poly.ite_prop (Poly.nat_lt_comp Poly.snd hm)
      (pv_app hcol hz (add_c (mul_c (Poly.comp hp hz) hm) Poly.snd)) (const_c 0)

theorem vecCode_c {m : α → ℕ} (hm : Poly m) {L : α → List Unit} (hL : Poly L) (hbd : ∀ z, m z ≤ (L z).length)
    {v : α → Vec} (hv : PV v) : Poly (fun z => vecCode (m z) (v z)) :=
  Poly.list_flatMap (f := fun z j => encInt (v z j))
    (cons_c (ilt_c hv (const_c 0)) (encNat_c (inatAbs_c hv))) (range_bd_c hm hL hbd)

end
end PPADSIS.SubexpSIS.U6P

end

/-! ## Solutions.Sim_step -/
section

/-! # Clocked simulation of a `FinTM2` machine: the encoded step -/

namespace PPADSIS.SubexpSIS.Sim
open Turing CircuitLowerBound.Tab Classical PPADSIS.SubexpSIS.GC PPADSIS.SubexpSIS.Line

/-- Length-prefixed list. -/
def lp (l : List ℕ) : List ℕ := l.length :: l



variable (N : TM2ComputableAux Bool Bool)

noncomputable def KL : List N.tm.K := Finset.univ.toList
noncomputable def SL (k : N.tm.K) : List (N.tm.Γ k) := (Finset.univ : Finset (Sym N k)).toList.map Subtype.val
noncomputable def HL : List (Option N.tm.Λ × N.tm.σ) := Finset.univ.toList

/-- The index of a symbol. -/
noncomputable def ix (k : N.tm.K) (a : N.tm.Γ k) : ℕ := (SL N k).idxOf a

/-- **The encoding of a configuration**: head index and the stacks as symbol indices. -/
noncomputable def encC (c : N.tm.Cfg) : ℕ × List (List ℕ) :=
  ((HL N).idxOf (c.l, c.var), (KL N).map (fun k => (c.stk k).map (ix N k)))

/-- The key of an encoded configuration: head index and length-prefixed tops. -/
def keyOf (D : ℕ) (E : ℕ × List (List ℕ)) : ℕ × List ℕ := (E.1, (E.2.map (List.take D)).flatMap lp)

/-- Cases with allowed symbols. -/
abbrev GCase : Type := Option N.tm.Λ × N.tm.σ × (∀ k : N.tm.K, Fin (dep N) → Option (Sym N k))

noncomputable instance : Fintype (GCase N) := inferInstance

def toCase (γ : GCase N) : Case N := (γ.1, γ.2.1, fun k j => (γ.2.2 k j).map Subtype.val)

noncomputable def keyCase (γ : GCase N) : ℕ × List ℕ :=
  ((HL N).idxOf (γ.1, γ.2.1),
    ((KL N).map (fun k => (pref (List.ofFn ((toCase N γ).2.2 k))).map (ix N k))).flatMap lp)

noncomputable def valCase (γ : GCase N) : ℕ × List (List ℕ) := encC N (nxt N (toCase N γ))

/-- **The transition table.** -/
noncomputable def tbl : List ((ℕ × List ℕ) × (ℕ × List (List ℕ))) :=
  (Finset.univ : Finset (GCase N)).toList.map (fun γ => (keyCase N γ, valCase N γ))

def look (T : List ((ℕ × List ℕ) × (ℕ × List (List ℕ)))) (key : ℕ × List ℕ) : List (ℕ × List (List ℕ)) :=
  (T.filter (fun e => decide (e.1.1 = key.1) && eqN e.1.2 key.2)).map Prod.snd

/-- **One encoded step.** -/
def stepT (T : List ((ℕ × List ℕ) × (ℕ × List (List ℕ)))) (D : ℕ) (E : ℕ × List (List ℕ)) :
    ℕ × List (List ℕ) :=
  if (look T (keyOf D E)).isEmpty then E
  else (((look T (keyOf D E)).head?.getD E).1,
    (((look T (keyOf D E)).head?.getD E).2.zip E.2).map (fun p => p.1 ++ p.2.drop D))

noncomputable def stepE : ℕ × List (List ℕ) → ℕ × List (List ℕ) := stepT (tbl N) (dep N)

/-! ### Correctness of one step -/














end PPADSIS.SubexpSIS.Sim

end

/-! ## Solutions.Sim_poly -/
section

/-! # Clocked simulation of a `FinTM2` machine is polynomial time -/

namespace PPADSIS.SubexpSIS.Sim
open Turing CircuitLowerBound.Tab Classical PPADSIS.SubexpSIS.GC PPADSIS.SubexpSIS.Line
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse

/-! ### Code lengths -/






/-! ### The generic encoded step -/







/-! ### Polynomial time of the encoded step -/

section P
variable {α : Type} [Coding α] [Inhabited α]




end P




/-! ### The simulator -/

variable (N : TM2ComputableAux Bool Bool)



noncomputable def cIn (b : Bool) : ℕ := ix N N.tm.k₀ (N.inputAlphabet.symm b)

/-- The encoded initial configuration. -/
noncomputable def initE (w : List Bool) : ℕ × List (List ℕ) :=
  ((HL N).idxOf (some N.tm.main, N.tm.initialState),
    (List.range (KL N).length).map (fun i => if i = (KL N).idxOf N.tm.k₀ then
      w.map (fun b => if b then cIn N true else cIn N false) else []))

noncomputable def OB : List Bool := (SL N N.tm.k₁).map N.outputAlphabet

/-- Reading the output stack. -/
noncomputable def decOut (E : ℕ × List (List ℕ)) : List Bool :=
  ((E.2)[(KL N).idxOf N.tm.k₁]?.getD []).map (fun j => (OB N)[j]?.getD false)

/-- **The clocked simulator**: run the machine for `|u|` steps on `w` and read the output stack. -/
noncomputable def sim (x : List Unit × List Bool) : List Bool :=
  decOut N (x.1.foldl (fun g _ => stepE N g) (initE N x.2))








end PPADSIS.SubexpSIS.Sim

end

/-! ## Solutions.R4_dat -/
section

/-! # Corollary 4.8: the successor and verifier word maps -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Concrete PPADSIS.SubexpSIS.Reduction
open PPADSIS.SubexpSIS.Pebble

/-- `1^n`. -/
def un (n : ℕ) : List Bool := List.replicate n true

/-- The hard-wired data: `H, m, Tu` in unary, then `crs` and `pp`. -/
def datE (H m Tu : ℕ) (crs pp : List Bool) : List Bool :=
  encStr (un H) ++ encStr (un m) ++ encStr (un Tu) ++ encStr crs ++ encStr pp


def r1 (d : List Bool) : List Bool := d.drop (pLen d)


variable (NU NV : Turing.TM2ComputableAux Bool Bool)



/-! ### Parsing -/





/-! ### Polynomial time -/

theorem r1_c {α : Type} [Coding α] [Inhabited α] {d : α → List Bool} (hd : Poly d) : Poly (fun x => r1 (d x)) := by
  unfold r1; exact drop_c hd (pLen_c hd)













end PPADSIS.SubexpSIS.R4

end

/-! ## Solutions.R4_inst -/
section

/-! # Corollary 4.8: the RSVL instance -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Concrete PPADSIS.SubexpSIS.Reduction
open PPADSIS.SubexpSIS Polynomial

/-- Uniform circuits for a polynomial-time word map. -/
noncomputable def fam {f : List Bool → List Bool} (hf : Poly f) : ℕ → ℕ → Circuit :=
  Classical.choose (uniform_circuits (wordProgram hf))

theorem fam_spec {f : List Bool → List Bool} (hf : Poly f) :
    Poly (fun u : List Unit × List Unit => (fam hf u.1.length u.2.length).enc) ∧
    ∃ c : ℕ, ∀ n m : ℕ, (fam hf n m).WF ∧ (fam hf n m).nIn = n ∧ (fam hf n m).outs.length = m ∧
      (fam hf n m).size ≤ (n + m + 2) ^ c ∧
      ∀ x : List Bool, x.length = n → (f x).length = m → (fam hf n m).eval x = f x :=
  Classical.choose_spec (uniform_circuits (wordProgram hf))

/-- **What the proof uses about `U` and `(F, D)`**, with the algorithms as clocked simulations. -/
structure Kit (U : UUSNARG) (Z : TreePuzzle) where
  G : ℕ → List Bool → RTC
  G_spec : ∀ p x, (G p x).WF ∧ (G p x).p = p ∧ (G p x).output = Z.F (2 ^ p) x
  N : ℕ[X]
  N_spec : ∀ lam z, Z.D.InSupport (2 ^ U.H lam, lam) z → (G (U.H lam) z).size ≤ N.eval lam
  k : ℕ
  ℓ : ℕ → ℕ → ℕ
  NP : Turing.TM2ComputableAux Bool Bool
  NI : Turing.TM2ComputableAux Bool Bool
  NU : Turing.TM2ComputableAux Bool Bool
  NV : Turing.TM2ComputableAux Bool Bool
  NO : Turing.TM2ComputableAux Bool Bool
  sP : ∀ a, U.Honest a → ∀ u : List Unit, (a.1 + a.2.1 + 2) ^ k ≤ u.length →
    Sim.sim NP (u, encPair a.2.2.2 a.2.2.1.enc) = U.preprocess a.2.2.2 a.2.2.1
  sI : ∀ a, U.Honest a → ∀ u : List Unit, (a.1 + a.2.1 + 2) ^ k ≤ u.length →
    Sim.sim NI (u, encPair a.2.2.2 (U.preprocess a.2.2.2 a.2.2.1)) = U.init a.2.2.2 (U.preprocess a.2.2.2 a.2.2.1)
  sU : ∀ a st, U.Honest a → st.length = ℓ a.1 a.2.1 → ∀ u : List Unit, (a.1 + a.2.1 + 2) ^ k ≤ u.length →
    Sim.sim NU (u, encPair a.2.2.2 (encPair (U.preprocess a.2.2.2 a.2.2.1) st)) =
      U.update a.2.2.2 (U.preprocess a.2.2.2 a.2.2.1) st
  sV : ∀ a t st, U.Honest a → t ≤ 2 ^ a.2.2.1.p → st.length = ℓ a.1 a.2.1 → ∀ u : List Unit,
    (a.1 + a.2.1 + 2) ^ k ≤ u.length →
    Sim.sim NV (u, encPair a.2.2.2 (encPair (U.preprocess a.2.2.2 a.2.2.1) (encNat t ++ st))) =
      [U.verify a.2.2.2 (U.preprocess a.2.2.2 a.2.2.1) t st]
  sO : ∀ a st, U.Honest a → st.length = ℓ a.1 a.2.1 → ∀ u : List Unit, (a.1 + a.2.1 + 2) ^ k ≤ u.length →
    Sim.sim NO (u, encPair a.2.2.2 (encPair (U.preprocess a.2.2.2 a.2.2.1) st)) =
      UUSNARG.encOpt (U.output a.2.2.2 (U.preprocess a.2.2.2 a.2.2.1) st)
  lenI : ∀ a, U.Honest a → (U.init a.2.2.2 (U.preprocess a.2.2.2 a.2.2.1)).length = ℓ a.1 a.2.1
  lenU : ∀ a st, U.Honest a → st.length = ℓ a.1 a.2.1 →
    (U.update a.2.2.2 (U.preprocess a.2.2.2 a.2.2.1) st).length = ℓ a.1 a.2.1

variable {U : UUSNARG} {Z : TreePuzzle} (K : Kit U Z)

/-! ### The instance determined by `λ`, `crs`, a puzzle `z` and a padding length `B` -/

section Inst
variable (lam : ℕ) (crs z : List Bool) (B : ℕ)

noncomputable def Cz : RTC := K.G (U.H lam) z



end Inst


/-! ### The honest path and acceptance -/


section P
variable (lam : ℕ) (crs z : List Bool) (B : ℕ)
variable (hon : U.Honest (lam, K.N.eval lam, Cz K lam z, crs))
include hon






end P


/-! ### The promise and the solutions -/



section Q
variable (lam : ℕ) (crs z : List Bool) (B : ℕ)
variable (hon : U.Honest (lam, K.N.eval lam, Cz K lam z, crs)) (hC : U.Complete)
include hon hC






end Q

end PPADSIS.SubexpSIS.R4

end

/-! ## Solutions.R4_samp -/
section

/-! # Corollary 4.8: the instance description, computed in polynomial time -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Concrete PPADSIS.SubexpSIS.Reduction
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Pebble Polynomial

/-- The kit with polynomial-time forms of `H`, `Setup`, `D` and `G`. -/
structure KitP (U : UUSNARG) (Z : TreePuzzle) extends Kit U Z where
  gHh : List Bool → List Bool
  gHh_poly : Poly gHh
  gHh_eq : ∀ lam, gHh (unary lam) = unary (U.H lam)
  gG : List Bool → List Bool
  gG_poly : Poly gG
  gG_eq : ∀ p x, gG (encNat (2 ^ p) ++ x) = (G p x).enc
  gSet : List Bool → List Bool
  gSet_poly : Poly gSet
  gSet_eq : ∀ a c, c.length = U.setup.numCoins a → gSet (encStr (setupCode a) ++ c) = U.setup.run a c
  gD : List Bool → List Bool
  gD_poly : Poly gD
  gD_eq : ∀ a c, c.length = Z.D.numCoins a → gD (encStr (puzzleCode a) ++ c) = Z.D.run a c

variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z)

/-! ### The core map `(1^λ, crs, z) ↦ desc(RSVL[U, F, D])` -/

section Core
variable (Bp : ℕ[X])

def hL (x : List Bool × List Bool × List Bool) : ℕ := (KP.gHh x.1).length
def p2L (x : List Bool × List Bool × List Bool) : List Bool := encNat (2 ^ hL KP x)
def ccE (x : List Bool × List Bool × List Bool) : List Bool := KP.gG (p2L KP x ++ x.2.2)
noncomputable def tuL (x : List Bool × List Bool × List Bool) : ℕ := (x.1.length + KP.N.eval x.1.length + 2) ^ KP.k
noncomputable def ppL (x : List Bool × List Bool × List Bool) : List Bool :=
  Sim.sim KP.NP (List.replicate (tuL KP x) (), encPair x.2.1 (ccE KP x))
noncomputable def s0L (x : List Bool × List Bool × List Bool) : List Bool :=
  Sim.sim KP.NI (List.replicate (tuL KP x) (), encPair x.2.1 (ppL KP x))
noncomputable def mL (x : List Bool × List Bool × List Bool) : ℕ := hL KP x + 1 + (s0L KP x).length
noncomputable def datL (x : List Bool × List Bool × List Bool) : List Bool :=
  datE (hL KP x) (mL KP x) (tuL KP x) x.2.1 (ppL KP x)




end Core


/-! ### Polynomial time of the core map -/

section CoreP
variable (Bp : ℕ[X])





end CoreP


/-! ### Length bounds of polynomial-time maps -/


/-! ### The sampler -/

section Samp
variable (Bp : ℕ[X])



section E
variable (lam : ℕ) (c : List Bool)
  (hc : U.setup.numCoins (lam, KP.N.eval lam) + Z.D.numCoins (2 ^ U.H lam, lam) ≤ c.length)





end E



end Samp

end PPADSIS.SubexpSIS.R4

end

/-! ## Solutions.R4_dist -/
section

/-! # Corollary 4.8: the RSVL distribution -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Concrete PPADSIS.SubexpSIS.Reduction
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Pebble Polynomial

variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z)



/-- The coins of `Setup` and of `D`, read from the sampler's coins. -/
def coinS (nS1 : ℕ) (c : List Bool) : List Bool := c.take nS1
def coinD (nS1 nD2 : ℕ) (c : List Bool) : List Bool := (c.drop nS1).take nD2

noncomputable def nS1 (lam : ℕ) : ℕ := U.setup.numCoins (lam, KP.N.eval lam)
noncomputable def nD2 (_K : KitP U Z) (lam : ℕ) : ℕ := Z.D.numCoins (2 ^ U.H lam, lam)





/-! ### The coin and padding polynomials -/






section B
variable (P : ℕ[X]) (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)

noncomputable def crsC (lam : ℕ) (c : List Bool) : List Bool := U.setup.run (lam, KP.N.eval lam) (coinS (nS1 KP lam) c)
noncomputable def zC (lam : ℕ) (c : List Bool) : List Bool := Z.D.run (2 ^ U.H lam, lam) (coinD (nS1 KP lam) (nD2 KP lam) c)






end B


/-! ### Fixed description length and the promise -/




end PPADSIS.SubexpSIS.R4

end

/-! ## Solutions.R4_pipe -/
section

/-! # Pipelines: a polynomial-time map, a given circuit, and a polynomial-time map -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Reduction

/-- Reading wires `ws` of a run whose first `|x|` wires are the input `x`. -/
theorem read_inputs (gs : List Gate) (x : List Bool) (ws : List ℕ) (h : ∀ w ∈ ws, w < x.length) :
    ws.map (fun w => (run gs x).getD w false) = ws.map (fun w => x.getD w false) :=
  List.map_congr_left (fun w hw => run_getD_lt gs x (h w hw))

theorem range_getD (x : List Bool) (n : ℕ) (h : n ≤ x.length) :
    (List.range n).map (fun w => x.getD w false) = x.take n := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_take]
  rw [List.getD_eq_getElem]

theorem rangeOff_getD (x : List Bool) (n k : ℕ) (h : n + k ≤ x.length) :
    ((List.range k).map (n + ·)).map (fun w => x.getD w false) = (x.drop n).take k := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.map_map, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
    Function.comp]
  rw [List.getD_eq_getElem]

def Z0 (n kA : ℕ) : Circuit := ⟨n + kA, [], []⟩

theorem Z0_WF (n kA : ℕ) : (Z0 n kA).WF :=
  ⟨fun k hk => by simp [Z0] at hk, fun o ho => by simp [Z0] at ho, List.nodup_nil⟩

theorem stage1 (n kA : ℕ) (F : Circuit) (hF : F.WF) (hFn : F.nIn = n) :
    (GC.attach true (Z0 n kA) F (List.range n)).WF ∧ (GC.attach true (Z0 n kA) F (List.range n)).nIn = n + kA ∧
    (GC.attach true (Z0 n kA) F (List.range n)).outs.length = F.outs.length ∧
    (GC.attach true (Z0 n kA) F (List.range n)).size = n + kA + F.gates.length + F.outs.length ∧
    ∀ x : List Bool, x.length = n + kA → (GC.attach true (Z0 n kA) F (List.range n)).eval x = F.eval (x.take n) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := GC.attach_spec true (Z0 n kA) F (List.range n) (Z0_WF n kA) hF (by simp [hFn])
    (by intro w hw; simp [Z0] at hw ⊢; omega)
  refine ⟨a1, a2, by rw [a3]; simp [Z0], by rw [a4]; simp [Z0, Circuit.size], fun x hx => ?_⟩
  rw [a5 x (by simpa [Z0] using hx)]
  simp only [if_true]
  have : (Z0 n kA).eval x = [] := by simp [Z0, Circuit.eval]
  rw [this, List.nil_append]
  congr 1
  simp only [Z0, run, List.foldl_nil]
  exact range_getD _ _ (by omega)

theorem stage2 (n kA : ℕ) (Z1 A : Circuit) (hZ1 : Z1.WF) (hA : A.WF) (hZn : Z1.nIn = n + kA)
    (hAn : A.nIn = Z1.outs.length + kA) :
    let Z2 := GC.attach true Z1 A (Z1.outs ++ (List.range kA).map (n + ·))
    Z2.WF ∧ Z2.nIn = n + kA ∧ Z2.outs.length = Z1.outs.length + A.outs.length ∧
    Z2.size = Z1.size + A.gates.length + A.outs.length ∧
    ∀ x : List Bool, x.length = n + kA → Z2.eval x = Z1.eval x ++ A.eval (Z1.eval x ++ (x.drop n).take kA) := by
  intro Z2
  obtain ⟨b1, b2, b3, b4, b5⟩ := GC.attach_spec true Z1 A (Z1.outs ++ (List.range kA).map (n + ·)) hZ1 hA
    (by simp [hAn])
    (by
      intro w hw
      simp only [List.mem_append, List.mem_map, List.mem_range] at hw
      rcases hw with hw | ⟨i, hi, rfl⟩
      · exact hZ1.2.1 w hw
      · rw [hZn]; omega)
  refine ⟨b1, by rw [b2, hZn], by rw [b3]; simp, b4, fun x hx => ?_⟩
  rw [b5 x (by rw [hZn, hx])]
  simp only [if_true, List.map_append]
  rw [← eval_eq_run, read_inputs _ _ _ (by intro w hw; simp at hw; obtain ⟨i, hi, rfl⟩ := hw; omega),
    rangeOff_getD _ _ _ (by omega)]

theorem stage3 (n kA e : ℕ) (Z2 F2 : Circuit) (hZ2 : Z2.WF) (hF2 : F2.WF) (hZn : Z2.nIn = n + kA)
    (he : e ≤ Z2.outs.length) (hF2n : F2.nIn = Z2.outs.length - e + n) :
    let K := GC.attach false Z2 F2 (Z2.outs.drop e ++ List.range n)
    K.WF ∧ K.nIn = n + kA ∧ K.outs.length = F2.outs.length ∧ K.size = Z2.size + F2.gates.length + F2.outs.length ∧
    ∀ x : List Bool, x.length = n + kA → K.eval x = F2.eval ((Z2.eval x).drop e ++ x.take n) := by
  intro K
  obtain ⟨d1, d2, d3, d4, d5⟩ := GC.attach_spec false Z2 F2 (Z2.outs.drop e ++ List.range n) hZ2 hF2
    (by simp [hF2n])
    (by
      intro w hw
      simp only [List.mem_append, List.mem_range] at hw
      rcases hw with hw | hw
      · exact hZ2.2.1 w (List.mem_of_mem_drop hw)
      · rw [hZn]; omega)
  refine ⟨d1, by rw [d2, hZn], by rw [d3]; simp, d4, fun x hx => ?_⟩
  rw [d5 x (by rw [hZn, hx])]
  simp only [Bool.false_eq_true, if_false, List.nil_append, List.map_append, List.map_drop]
  rw [← eval_eq_run, read_inputs _ _ _ (by intro w hw; simp at hw; omega), range_getD _ _ (by omega)]

/-- **The pipeline circuit.** -/
noncomputable def pipeK {f1 f2 : List Bool → List Bool} (hf1 : Poly f1) (hf2 : Poly f2)
    (A : Circuit) (n e kA rA r : ℕ) (T1 T2 : List Bool) : Circuit :=
  GC.attach false
    (GC.attach true (GC.attach true (Z0 n kA) (hw n T1 (fam hf1 (n + T1.length) e)) (List.range n)) A
      ((GC.attach true (Z0 n kA) (hw n T1 (fam hf1 (n + T1.length) e)) (List.range n)).outs ++
        (List.range kA).map (n + ·)))
    (hw (rA + n) T2 (fam hf2 (rA + n + T2.length) r))
    ((GC.attach true (GC.attach true (Z0 n kA) (hw n T1 (fam hf1 (n + T1.length) e)) (List.range n)) A
      ((GC.attach true (Z0 n kA) (hw n T1 (fam hf1 (n + T1.length) e)) (List.range n)).outs ++
        (List.range kA).map (n + ·))).outs.drop e ++ List.range n)

set_option maxHeartbeats 1000000 in
theorem pipe_spec {f1 f2 : List Bool → List Bool} (hf1 : Poly f1) (hf2 : Poly f2) :
    ∃ c : ℕ, ∀ (A : Circuit) (n e kA rA r : ℕ) (T1 T2 : List Bool), A.WF → A.nIn = e + kA → A.outs.length = rA →
      (pipeK hf1 hf2 A n e kA rA r T1 T2).WF ∧ (pipeK hf1 hf2 A n e kA rA r T1 T2).nIn = n + kA ∧
      (pipeK hf1 hf2 A n e kA rA r T1 T2).outs.length = r ∧
      (pipeK hf1 hf2 A n e kA rA r T1 T2).size ≤ A.size + (n + kA + e + rA + r + T1.length + T2.length + 2) ^ c ∧
      ∀ X cA : List Bool, X.length = n → cA.length = kA → (f1 (X ++ T1)).length = e →
        (f2 (A.eval (f1 (X ++ T1) ++ cA) ++ X ++ T2)).length = r →
        (pipeK hf1 hf2 A n e kA rA r T1 T2).eval (X ++ cA) = f2 (A.eval (f1 (X ++ T1) ++ cA) ++ X ++ T2) := by
  obtain ⟨-, c1, h1⟩ := fam_spec hf1
  obtain ⟨-, c2, h2⟩ := fam_spec hf2
  refine ⟨c1 + c2 + 3, fun A n e kA rA r T1 T2 hA hAn hAo => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := h1 (n + T1.length) e
  obtain ⟨k1, k2, k3, k4, k5⟩ := h2 (rA + n + T2.length) r
  have hF1w := hw_WF _ _ _ g1 g2
  have hF2w := hw_WF _ _ _ k1 k2
  obtain ⟨a1, a2, a3, a4, a5⟩ := stage1 n kA (hw n T1 (fam hf1 (n + T1.length) e)) hF1w rfl
  generalize hZ1 : GC.attach true (Z0 n kA) (hw n T1 (fam hf1 (n + T1.length) e)) (List.range n) = Z1 at *
  have hZ1o : Z1.outs.length = e := by rw [a3]; simp [hw, g3]
  obtain ⟨b1, b2, b3, b4, b5⟩ := stage2 n kA Z1 A a1 hA a2 (by rw [hAn, hZ1o])
  generalize hZ2 : GC.attach true Z1 A (Z1.outs ++ (List.range kA).map (n + ·)) = Z2 at *
  have hZ2o : Z2.outs.length = e + rA := by rw [b3, hZ1o, hAo]
  obtain ⟨d1, d2, d3, d4, d5⟩ := stage3 n kA e Z2 _ b1 hF2w b2 (by omega) (by show rA + n = Z2.outs.length - e + n; omega)
  unfold pipeK
  rw [hZ1, hZ2]
  refine ⟨d1, d2, by rw [d3]; simp [hw, k3], ?_, ?_⟩
  · rw [d4, b4, a4]
    have sF1 : (hw n T1 (fam hf1 (n + T1.length) e)).gates.length + (hw n T1 (fam hf1 (n + T1.length) e)).outs.length
        ≤ T1.length + (n + T1.length + e + 2) ^ c1 + e := by
      simp only [hw, List.length_append, List.length_map, g3]
      have : (fam hf1 (n + T1.length) e).gates.length ≤ (fam hf1 (n + T1.length) e).size := by
        unfold Circuit.size; omega
      omega
    have sF2 : (hw (rA + n) T2 (fam hf2 (rA + n + T2.length) r)).gates.length +
        (hw (rA + n) T2 (fam hf2 (rA + n + T2.length) r)).outs.length ≤ T2.length + (rA + n + T2.length + r + 2) ^ c2 + r := by
      simp only [hw, List.length_append, List.length_map, k3]
      have : (fam hf2 (rA + n + T2.length) r).gates.length ≤ (fam hf2 (rA + n + T2.length) r).size := by
        unfold Circuit.size; omega
      omega
    generalize hY : n + kA + e + rA + r + T1.length + T2.length + 2 = Y
    have hY2 : 2 ≤ Y := by omega
    have p1 : (n + T1.length + e + 2) ^ c1 ≤ Y ^ (c1 + c2 + 1) :=
      (Nat.pow_le_pow_left (by omega) c1).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have p2 : (rA + n + T2.length + r + 2) ^ c2 ≤ Y ^ (c1 + c2 + 1) :=
      (Nat.pow_le_pow_left (by omega) c2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have p3 : Y ≤ Y ^ (c1 + c2 + 1) := by
      calc Y = Y ^ 1 := (pow_one Y).symm
        _ ≤ Y ^ (c1 + c2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have p4 : 4 * Y ^ (c1 + c2 + 1) ≤ Y ^ (c1 + c2 + 3) := by
      have e5 : Y ^ (c1 + c2 + 3) = Y ^ (c1 + c2 + 1) * Y ^ 2 := by rw [← pow_add]
      have : 4 ≤ Y ^ 2 := by have := Nat.pow_le_pow_left hY2 2; simpa using this
      rw [e5]
      calc 4 * Y ^ (c1 + c2 + 1) = Y ^ (c1 + c2 + 1) * 4 := by ring
        _ ≤ Y ^ (c1 + c2 + 1) * Y ^ 2 := Nat.mul_le_mul_left _ this
    have hAs : A.gates.length + A.outs.length ≤ A.size + rA := by unfold Circuit.size; omega
    omega
  · intro X cA hX hcA hf1l hf2l
    have hx : (X ++ cA).length = n + kA := by simp [hX, hcA]
    have htake : (X ++ cA).take n = X := List.take_left' hX
    have hF1e : (hw n T1 (fam hf1 (n + T1.length) e)).eval X = f1 (X ++ T1) := by
      rw [hw_eval]; exact g5 _ (by simp [hX]) hf1l
    have hZ1v : Z1.eval (X ++ cA) = f1 (X ++ T1) := by rw [a5 _ hx, htake, hF1e]
    have hcA' : ((X ++ cA).drop n).take kA = cA := by rw [List.drop_left' hX, List.take_of_length_le (by omega)]
    have hZ2v : Z2.eval (X ++ cA) = f1 (X ++ T1) ++ A.eval (f1 (X ++ T1) ++ cA) := by
      rw [b5 _ hx, hZ1v, hcA']
    rw [d5 _ hx, hZ2v, List.drop_left' hf1l, htake, hw_eval]
    refine k5 _ ?_ (by simpa [List.append_assoc] using hf2l)
    have hAe : (A.eval (f1 (X ++ T1) ++ cA)).length = rA := by rw [← hAo]; simp [Circuit.eval]
    simp [hAe, hX]; ring

end PPADSIS.SubexpSIS.R4

end

/-! ## Solutions.R4_pprob -/
section

/-! # Probabilities of pipelines -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Reduction

theorem sum_split' (L R : ℕ) (f : (Fin (L + R) → Bool) → ℝ) :
    ∑ c, f c = ∑ a : Fin L → Bool, ∑ b : Fin R → Bool, f (Fin.append a b) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv L R) _ _ (fun _ => rfl)).symm

theorem coinAvg_split (L R : ℕ) (f : (Fin (L + R) → Bool) → ℝ) :
    coinAvg (L + R) f = coinAvg L (fun a => coinAvg R (fun b => f (Fin.append a b))) := by
  unfold coinAvg
  rw [sum_split', ← Finset.sum_div, div_div, pow_add, mul_comm]

open Classical in
/-- The success probability of a circuit, when it runs. -/
theorem prob_run (B : ProbCircuit) (x : List Bool) (E : List Bool → Prop) (h : B.circ.nIn = x.length + B.coins) :
    B.prob x E = coinAvg B.coins (fun c => if E (B.circ.eval (x ++ List.ofFn c)) then 1 else 0) := by
  unfold ProbCircuit.prob ProbCircuit.out
  congr 1; funext c
  rw [if_pos h]

open Classical in
theorem prob_fail (B : ProbCircuit) (x : List Bool) (E : List Bool → Prop) (h : ¬ B.circ.nIn = x.length + B.coins) :
    B.prob x E = 0 := by
  unfold ProbCircuit.prob ProbCircuit.out coinAvg
  simp [h]

/-- The probabilistic pipeline: challenge `X0`, own coins `d`, then `A`'s coins. -/
noncomputable def pipeP {f1 f2 : List Bool → List Bool} (hf1 : Poly f1) (hf2 : Poly f2) (A : ProbCircuit)
    (n0 d e r : ℕ) (T1 T2 : List Bool) : ProbCircuit :=
  ⟨pipeK hf1 hf2 A.circ (n0 + d) e A.coins A.circ.outs.length r T1 T2, d + A.coins⟩

open Classical in
theorem pipeP_prob {f1 f2 : List Bool → List Bool} (hf1 : Poly f1) (hf2 : Poly f2) (A : ProbCircuit)
    (hA : A.circ.WF) (n0 d e r : ℕ) (T1 T2 : List Bool) (hAn : A.circ.nIn = e + A.coins)
    (X0 : List Bool) (hX0 : X0.length = n0)
    (h1 : ∀ own : List Bool, own.length = d → (f1 (X0 ++ own ++ T1)).length = e)
    (h2 : ∀ own cA : List Bool, own.length = d → cA.length = A.coins →
      (f2 (A.circ.eval (f1 (X0 ++ own ++ T1) ++ cA) ++ (X0 ++ own) ++ T2)).length = r) (Ev : List Bool → Prop) :
    (pipeP hf1 hf2 A n0 d e r T1 T2).prob X0 Ev =
      coinAvg d (fun own => coinAvg A.coins (fun cA =>
        if Ev (f2 (A.circ.eval (f1 (X0 ++ List.ofFn own ++ T1) ++ List.ofFn cA) ++ (X0 ++ List.ofFn own) ++ T2))
        then 1 else 0)) := by
  obtain ⟨c, hc⟩ := pipe_spec hf1 hf2
  obtain ⟨k1, k2, k3, k4, k5⟩ := hc A.circ (n0 + d) e A.coins A.circ.outs.length r T1 T2 hA hAn rfl
  rw [prob_run _ _ _ (by simp only [pipeP]; rw [k2, hX0]; ring)]
  simp only [pipeP]
  rw [coinAvg_split]
  apply congrArg (coinAvg d); funext own
  apply congrArg (coinAvg A.coins); funext cA
  have heval : (pipeK hf1 hf2 A.circ (n0 + d) e A.coins A.circ.outs.length r T1 T2).eval
      (X0 ++ List.ofFn (Fin.append own cA)) =
      f2 (A.circ.eval (f1 (X0 ++ List.ofFn own ++ T1) ++ List.ofFn cA) ++ (X0 ++ List.ofFn own) ++ T2) := by
    rw [List.ofFn_fin_append, ← List.append_assoc,
      k5 _ _ (by simp [hX0]) (by simp) (h1 _ (by simp)) (h2 _ _ (by simp) (by simp))]
  simp only [heval]

end PPADSIS.SubexpSIS.R4

end

/-! ## Solutions.R4_words -/
section

/-! # Corollary 4.8: hard-wired parameters and dummy triples -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction
open PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Concrete

/-- Hard-wired natural parameters, in unary, read from the end. -/
def parT (fs : List ℕ) : List Bool := (fs.flatMap (fun a => encStr (un a))).reverse

def fld (w : List Bool) (i : ℕ) : ℕ := (pBits (r1^[i] w.reverse)).length

theorem r1_enc (x rest : List Bool) : r1 (encStr x ++ rest) = rest := drop_enc x rest

theorem fld_parT (x : List Bool) : ∀ (fs : List ℕ) (i : ℕ), i < fs.length → fld (x ++ parT fs) i = fs[i]!
  | [], i, h => absurd h (by simp)
  | a :: fs, 0, _ => by
    simp only [fld, parT, List.reverse_append, List.reverse_reverse, Function.iterate_zero, id,
      List.flatMap_cons, List.append_assoc]
    rw [pBits_enc]; simp [un]
  | a :: fs, i + 1, h => by
    have ih := fld_parT x fs i (by simpa using h)
    simp only [fld, parT, List.reverse_append, List.reverse_reverse, List.flatMap_cons, List.append_assoc] at ih ⊢
    rw [Function.iterate_succ_apply, r1_enc]
    simpa using ih

theorem iter_r1_c {α : Type} [Coding α] [Inhabited α] {w : α → List Bool} (hw : Poly w) :
    ∀ i, Poly (fun x => r1^[i] (w x))
  | 0 => by simpa using hw
  | i + 1 => by
    have := iter_r1_c hw i
    have e : (fun x => r1^[i + 1] (w x)) = fun x => r1 (r1^[i] (w x)) := by
      funext x; rw [Function.iterate_succ_apply']
    rw [e]; exact r1_c this

theorem fld_c {α : Type} [Coding α] [Inhabited α] {w : α → List Bool} (hw : Poly w) (i : ℕ) :
    Poly (fun x => fld (w x) i) := by
  unfold fld
  exact len_c (pBits_c (iter_r1_c (Poly.comp QMCNumericRuntime.parser_reverse_poly hw) i))

theorem fldU_c {α : Type} [Coding α] [Inhabited α] {w : α → List Bool} (hw : Poly w) (i : ℕ) :
    Poly (fun x => un (fld (w x) i)) := by
  have e : (fun x => un (fld (w x) i)) = fun x => (pBits (r1^[i] (w x).reverse)).map (fun _ => true) := by
    funext x; simp [un, fld, List.map_const']
  rw [e]
  exact Poly.list_map (f := fun (_ : α) (_ : Bool) => true) (const_c true)
    (pBits_c (iter_r1_c (Poly.comp QMCNumericRuntime.parser_reverse_poly hw) i))

/-! ### Dummy triples -/








/-! ### The four word maps of the reduction -/

section W
variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z) (Bp : Polynomial ℕ)












end W


section WP
variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z) (Bp : Polynomial ℕ)
variable {α : Type} [Coding α] [Inhabited α]















end WP

end PPADSIS.SubexpSIS.R4

end

/-! ## Solutions.U6_challenge -/
section

/-! Building the setup string from a matrix challenge and hardwired data. -/
namespace PPADSIS.SubexpSIS.U6
open Finset PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.SisP PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.U6P

def compactMat (k count : ℕ) (xs : List Bool) : List Bool :=
  (List.range (min count xs.length)).flatMap (fun i => ((xs.drop (i*(k+1))).take (k+1)).tail)

theorem compact_blocks {n m : ℕ} (k : ℕ) (M : Fin n → Fin m → Fin (2^k)) :
    compactMat k (n*m) (cblocks (k+1) M).flatten = (cblocks k M).flatten := by
  unfold compactMat
  rw [cblocks_flat_len,min_eq_left (Nat.le_mul_of_pos_right _ (by omega))]
  have hl : ∀ x ∈ cblocks (k+1) M, x.length = k+1 := by
    intro _ hx
    simp only [cblocks,List.mem_flatten,List.mem_ofFn] at hx
    obtain ⟨row,⟨i,rfl⟩,hm⟩ := hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hm
    exact bitsBE_len _ _
  rw [List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp [cblocks_len])
  intro i h1 h2
  simp only [List.getElem_map,List.getElem_range]
  have hi : i < n*m := by simpa only [cblocks_len] using h2
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hi)
  let row : Fin n := ⟨i/m,(Nat.div_lt_iff_lt_mul hm).mpr hi⟩
  let col : Fin m := ⟨i%m,Nat.mod_lt _ hm⟩
  have ix : row.val*m+col.val = i := Nat.div_add_mod' _ _
  rw [block_get _ _ hl i (by simpa [cblocks_len] using hi)]
  have h₁ := cblocks_get (k+1) M row col
  have h₂ := cblocks_get k M row col
  simp only [ix] at h₁ h₂
  rw [h₁,h₂]; rfl

theorem compactMat_c {α : Type} [Coding α] [Inhabited α] {k n : α → ℕ} {xs : α → List Bool}
    (hk : Poly k) (hn : Poly n) (hx : Poly xs) : Poly (fun z => compactMat (k z) (n z) (xs z)) :=
  Poly.list_flatMap (f := fun z i => (((xs z).drop (i*(k z+1))).take (k z+1)).tail)
    (Poly.comp Poly.list_tail (take_c (drop_c (Poly.comp hx Poly.fst)
      (mul_c Poly.snd (add_c (Poly.comp hk Poly.fst) (const_c 1)))) (add_c (Poly.comp hk Poly.fst) (const_c 1))))
    (range_bd_c (min_c hn (len_c hx)) hx (fun z => min_le_right _ _))

def matHead (n m k : ℕ) := encNat n ++ encNat m ++ encNat (2^k)
def hdrS (l n : ℕ) := encStr (unary l) ++ encStr (unary n)

def crsPair (hdr data other : List Bool) (side : Bool) :=
  if side then hdr ++ other ++ data else hdr ++ data ++ other

/-- The input to the circuit starts with a matrix code. Its trailer supplies the setup
header, the other independent matrix, and the lengths of the fields. -/
def challengeMap (w : List Bool) : List Bool :=
  let x := w.take (fld w 0)
  let hdr := (w.drop (fld w 0 + fld w 2)).take (fld w 1)
  let other := (w.drop (fld w 0)).take (fld w 2)
  crsPair hdr (compactMat (fld w 4) (fld w 5) (x.drop (fld w 3))) other (decide (fld w 6 = 1))

def challengeAdvice (xlen hdlen k cnt : ℕ) (hdr : List Bool) (otherLen : ℕ) (side : Bool) :=
  hdr ++ parT [xlen,hdr.length,otherLen,hdlen,k,cnt,if side then 1 else 0]

theorem challengeMap_c : Poly challengeMap := by
  have hf (i : ℕ) : Poly (fun w : List Bool => fld w i) := fld_c Poly.identity i
  have hh := take_c (drop_c (Poly.identity (α := List Bool)) (add_c (hf 0) (hf 2))) (hf 1)
  have ho := take_c (drop_c (Poly.identity (α := List Bool)) (hf 0)) (hf 2)
  have hm := compactMat_c (hf 4) (hf 5) (drop_c (take_c (Poly.identity (α := List Bool)) (hf 0)) (hf 3))
  unfold challengeMap crsPair
  simp only [decide_eq_true_eq]
  exact Poly.ite_prop (Poly.nat_eq_comp (hf 6) (const_c 1)) (app_c (app_c hh ho) hm) (app_c (app_c hh hm) ho)

theorem challengeMap_eq {n m : ℕ} (k : ℕ) (M : Fin n → Fin m → Fin (2^k)) (hdr other : List Bool) (side : Bool) :
    challengeMap (encMat M ++ other ++ challengeAdvice (encMat M).length (matHead n m k).length k (n*m) hdr other.length side) =
      crsPair hdr (cblocks k M).flatten other side := by
  let fs : List ℕ := [(encMat M).length,hdr.length,other.length,(matHead n m k).length,k,n*m,if side then 1 else 0]
  let pre := (encMat M ++ other) ++ hdr
  rw [show encMat M ++ other ++ challengeAdvice (encMat M).length (matHead n m k).length k (n*m) hdr other.length side = pre ++ parT fs by simp [challengeAdvice,pre,fs,List.append_assoc]]
  unfold challengeMap
  have f0 : fld (pre ++ parT fs) 0 = (encMat M).length := fld_parT pre fs 0 (by simp [fs])
  have f1 : fld (pre ++ parT fs) 1 = hdr.length := fld_parT pre fs 1 (by simp [fs])
  have f2 : fld (pre ++ parT fs) 2 = other.length := fld_parT pre fs 2 (by simp [fs])
  have f3 : fld (pre ++ parT fs) 3 = (matHead n m k).length := fld_parT pre fs 3 (by simp [fs])
  have f4 : fld (pre ++ parT fs) 4 = k := fld_parT pre fs 4 (by simp [fs])
  have f5 : fld (pre ++ parT fs) 5 = n*m := fld_parT pre fs 5 (by simp [fs])
  have f6 : fld (pre ++ parT fs) 6 = (if side then 1 else 0) := fld_parT pre fs 6 (by simp [fs])
  simp only [f0,f1,f2,f3,f4,f5,f6,pre]
  have htake (x h o p : List Bool) : (((x++h)++o)++p).take x.length = x := by simp [List.append_assoc]
  have hhdr (x h o p : List Bool) : ((((x++h)++o)++p).drop x.length).take h.length = h := by simp [List.append_assoc]
  have hother (x h o p : List Bool) : ((((x++h)++o)++p).drop (x.length+h.length)).take o.length = o := by
    rw [← List.length_append, List.append_assoc, List.drop_left,List.take_left]
  rw [htake,hhdr,hother]
  have e : encMat M = matHead n m k ++ (cblocks (k+1) M).flatten := by
    simp only [encMat, matHead,cblocks,Nat.size_pow]
  rw [e, List.drop_left,compact_blocks]
  cases side <;> rfl

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_post -/
section

/-! Postprocessing the adversary output in the SIS circuit. The guessed output length
is supplied in unary, so the circuit also has a fixed output length on unsuccessful runs. -/
namespace PPADSIS.SubexpSIS.U6
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.U6P

def candidateCode (a b : ℕ) (crs y : List Bool) (kind o param : ℕ) :=
  let tail := quadTail (ℓC a b crs) y
  vecCode (mC (dC a b crs)) (candidate (dC a b crs) (wC a b crs) (crsV a b crs)
    (pBits tail) (pBits (sndW tail)) kind o param)

theorem candidateCode_c (a b : ℕ) {α : Type} [Coding α] [Inhabited α]
    {crs y : α → List Bool} {kind o param : α → ℕ} (hc : Poly crs) (hy : Poly y)
    (hk : Poly kind) (ho : Poly o) (hp : Poly param) :
    Poly (fun z => candidateCode a b (crs z) (y z) (kind z) (o z) (param z)) := by
  have ht := drop_c hy (sub_c (len_c hy) (add_c (mul_c (const_c 4) (ℓC_c a b hc)) (const_c 2)))
  have hd := dC_c a b hc
  exact vecCode_c (mC_c hd hd hd) (witE_c a b 8 hc) (bnd_m hd (witE_c a b 8 hc) (fun z => d8_le (crs z)))
    (candidate_c a b hc (pBits_c ht) (pBits_c (sndW_c ht)) hk ho hp)

theorem candidateCode_quad {a b : ℕ} (crs : List Bool) (C : RTC) (t : ℕ) (s s' : List Bool)
    (h : s.length = ℓC a b crs) (h' : s'.length = ℓC a b crs) (kind o param : ℕ) :
    candidateCode a b crs (UUSNARG.encQuad C t s s') kind o param =
      vecCode (mC (dC a b crs)) (candidate (dC a b crs) (wC a b crs) (crsV a b crs) s s' kind o param) := by
  simp only [candidateCode]
  rw [quadTail_eq _ _ _ _ h h',pBits_enc,show sndW (encStr s ++ encStr s') = encStr s' from drop_enc _ _]
  have hpb := pBits_enc s' []
  simpa only [List.append_nil] using congrArg (fun x => vecCode (mC (dC a b crs))
    (candidate (dC a b crs) (wC a b crs) (crsV a b crs) s x kind o param)) hpb

def postMap (a b : ℕ) (w : List Bool) : List Bool :=
  let y := w.take (fld w 0)
  let crs := challengeMap ((w.drop (fld w 0)).take (fld w 1))
  let out := candidateCode a b crs y (fld w 2) (fld w 3) (fld w 4)
  (out ++ R4.un (fld w 5)).take (fld w 5)

def postAdvice (T : List Bool) (xlen ylen kind o param r : ℕ) :=
  T ++ parT [ylen,xlen+T.length,kind,o,param,r]

theorem postMap_c (a b : ℕ) : Poly (postMap a b) := by
  have hf (i : ℕ) : Poly (fun w : List Bool => fld w i) := fld_c Poly.identity i
  have hi := take_c (drop_c (Poly.identity (α := List Bool)) (hf 0)) (hf 1)
  exact take_c (app_c (candidateCode_c a b (Poly.comp challengeMap_c hi) (take_c Poly.identity (hf 0)) (hf 2) (hf 3) (hf 4))
    (fldU_c Poly.identity 5)) (hf 5)

theorem postMap_eq (a b : ℕ) (y X T : List Bool) (kind o param r : ℕ) :
    postMap a b (y ++ X ++ postAdvice T X.length y.length kind o param r) =
      (candidateCode a b (challengeMap (X ++ T)) y kind o param ++ R4.un r).take r := by
  let fs := [y.length,X.length+T.length,kind,o,param,r]
  let pre := y ++ X ++ T
  rw [show y ++ X ++ postAdvice T X.length y.length kind o param r = pre ++ parT fs by simp [pre,fs,postAdvice,List.append_assoc]]
  have f0 : fld (pre ++ parT fs) 0 = y.length := fld_parT pre fs 0 (by simp [fs])
  have f1 : fld (pre ++ parT fs) 1 = X.length+T.length := fld_parT pre fs 1 (by simp [fs])
  have f2 : fld (pre ++ parT fs) 2 = kind := fld_parT pre fs 2 (by simp [fs])
  have f3 : fld (pre ++ parT fs) 3 = o := fld_parT pre fs 3 (by simp [fs])
  have f4 : fld (pre ++ parT fs) 4 = param := fld_parT pre fs 4 (by simp [fs])
  have f5 : fld (pre ++ parT fs) 5 = r := fld_parT pre fs 5 (by simp [fs])
  have hy : (pre ++ parT fs).take y.length = y := by simp [pre,List.append_assoc]
  have hx : ((pre ++ parT fs).drop y.length).take (X.length+T.length) = X ++ T := by
    change (((y ++ X ++ T) ++ parT fs).drop y.length).take _ = _
    rw [List.append_assoc y, List.append_assoc y,List.drop_left,← List.length_append,List.take_left]
  simp only [postMap,f0,f1,f2,f3,f4,f5,hy,hx]

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_regime -/
section

/-! Parameters for the SIS challenge used by the state-uniqueness reduction. -/
namespace PPADSIS.SubexpSIS.U6
open PPADSIS.SubexpSIS Polynomial

theorem poly_diag {f : ℕ → ℕ → ℕ} (N : ℕ[X])
    (hf : ∃ c k, ∀ l n, f l n ≤ c*(l+n+2)^k) : PolyBounded (fun l => f l (N.eval l)) := by
  obtain ⟨c,k,h⟩ := hf
  obtain ⟨j,hj⟩ := Compile.poly_bound N
  refine ⟨(j+2)*(c+k),fun l => ?_⟩
  have hl : l+N.eval l+2 ≤ (l+2)^(j+2) := by
    have h1 : l+2 ≤ (l+2)^(j+1) := Nat.le_self_pow (by omega) _
    have h2 : N.eval l ≤ (l+2)^(j+1) := (hj l).trans (Nat.pow_le_pow_right (by omega) (by omega))
    rw [show j+2 = (j+1)+1 from rfl,pow_succ]
    nlinarith
  exact (pb_fin (by omega) (h l (N.eval l))).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left hl _)

theorem sis_regime {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (N : ℕ[X]) :
    let n := fun l => nS a b l (N.eval l)
    let m := fun l => mS a b l (N.eval l)
    let q := fun l => 2 ^ lqS a b l (N.eval l)
    let e := (a : ℝ) / b
    SISeParams e n m q ∧ ∀ l, q l ≤ 2 ^ (2*⌈(n l : ℝ)^e⌉₊) := by
  dsimp only
  have hb : 1 ≤ b := by omega
  have hnd (l n : ℕ) : nS a b l n ≤ dS a b l n := Nat.le_mul_of_pos_right _ (lqS_pos l n)
  have hex (l n : ℕ) : (nS a b l n : ℝ)^((a : ℝ)/b) = (tP a b (l+1) n ^ a : ℕ) := par_rpow hb _ _
  obtain ⟨c,k,hd⟩ := dS_pb a b
  refine ⟨⟨poly_diag N ⟨c,k,fun l n => (hnd l n).trans (hd l n)⟩, ⟨1,by norm_num,0,fun l _ => ?_⟩,
    poly_diag N ⟨_,_,fun l n => pbM (pbM (pbM (pbC 2 _) (hd l n)) (hd l n)) (hd l n)⟩,
    fun l => ⟨_,rfl⟩, fun l => ?_, ⟨2,fun l => ?_⟩⟩, fun l => ?_⟩
  · rw [Real.rpow_one]
    exact_mod_cast (show l ≤ nS a b l (N.eval l) from
      ((show l ≤ l+1+N.eval l+2 by omega).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (tP_ge (a := a) (b := b) (l+1) (N.eval l)))).trans
        (Nat.le_self_pow (by omega : b ≠ 0) _))
  · let nv := N.eval l
    let n := nS a b l nv
    let m := mS a b l nv
    let T := tP a b (l+1) nv ^ a
    have h1 : n*n ≤ m := by
      have hs := hnd l nv
      have hpos := dP_pos (a := a) (b := b) (l+1) nv
      change 0 < dS a b l nv at hpos
      change nS a b l nv * nS a b l nv ≤ 2*dS a b l nv*dS a b l nv*dS a b l nv
      exact (Nat.mul_le_mul hs hs).trans (by nlinarith [Nat.mul_le_mul_right (dS a b l nv * dS a b l nv) hpos])
    have hsqrt : (n : ℝ) ≤ Real.sqrt (m : ℝ) := (Real.le_sqrt (by positivity) (by positivity)).2 (by exact_mod_cast (by simpa [sq] using h1 : n^2 ≤ m))
    have hnm : (n : ℝ)*Real.sqrt (m : ℝ) ≤ m := by
      calc _ ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
           _ = _ := Real.mul_self_sqrt (by positivity)
    have hBp : 1 ≤ BP a b (l+1) nv := by
      unfold BP
      have hS := (Sz_facts (dP_pos (a := a) (b := b) (l+1) nv) (L0 (dP a b (l+1) nv)+4)).2.2.2.2.2
      exact Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hS)
    have hm : m ≤ 2^T := (Nat.le_mul_of_pos_right _ (by omega : 0 < 2*BP a b (l+1) nv)).trans (par_extract ha _ _)
    unfold betaE
    rw [hex]
    change (n : ℝ) * Real.sqrt (m : ℝ) * (2 : ℝ) ^ (T : ℝ) ≤ ((2^(2*T) : ℕ) : ℝ)
    rw [Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat,two_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (hnm.trans (by exact_mod_cast hm)) (by positivity)
  · apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have ht := Nat.pow_le_pow_right (tP_pos (a := a) (b := b) (l+1) (N.eval l)) hab
    change 2*tP a b (l+1) (N.eval l)^a ≤ (tP a b (l+1) (N.eval l)^b+2)^2
    nlinarith
  · rw [hex,Nat.ceil_natCast]; exact le_rfl

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_sampler -/
section

/-! The setup distribution is a pair of independent, uniformly packed SIS matrices. -/
namespace PPADSIS.SubexpSIS.U6
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.SisP PPADSIS.SubexpSIS.R4
open Finset Polynomial

theorem setup_coins_le (a b l N : ℕ) : KS a b l N ≤ (scheme2 a b).setup.numCoins (l,N) := by
  have hd := U6P.dS_le a b l N
  have hcnt : KS a b l N = 4*(dS a b l N)^4 := by
    unfold KS mS mC L0
    change 2*nS a b l N*(2*dS a b l N*dS a b l N*dS a b l N)*lqS a b l N = _
    have h : dS a b l N = nS a b l N*lqS a b l N := rfl
    rw [h]; ring
  rw [hcnt]
  apply le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hd 4))
  simp only [scheme2_setup,scheme,CoinAlg.numCoins,cS,eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_ofNat,
    setupCode,unary,List.length_append,List.length_cons,List.length_replicate]
  unfold U6P.K0
  rw [show l + (N + 1) + 2 = l+N+3 by omega]
  simp only [mul_pow,← pow_mul]
  ring_nf
  exact le_rfl

theorem off_KS (a b l N : ℕ) : KS a b l N = offV a b l N + offV a b l N := by unfold KS offV; ring

theorem setup_pair (a b l N : ℕ) (x y : List Bool) (hx : x.length = offV a b l N)
    (hy : y.length = offV a b l N) : (scheme2 a b).setup.InSupport (l,N) (hdrS l N ++ x ++ y) := by
  let R := (scheme2 a b).setup.numCoins (l,N) - KS a b l N
  refine ⟨(x++y) ++ List.replicate R false, ?_, ?_⟩
  · simp only [List.length_append,List.length_replicate,hx,hy,R]
    have := setup_coins_le a b l N
    rw [off_KS] at this ⊢
    omega
  · change hdrS l N ++ (((x++y) ++ List.replicate R false).take (KS a b l N)) = _
    rw [List.take_left' (by simp [hx,hy,off_KS]),List.append_assoc]

theorem setup_avg (a b l N : ℕ) (f : List Bool → ℝ) :
    coinAvg ((scheme2 a b).setup.numCoins (l,N)) (fun cs => f ((scheme2 a b).setup.run (l,N) (List.ofFn cs))) =
      coinAvg (offV a b l N) (fun x => coinAvg (offV a b l N) (fun y => f (hdrS l N ++ List.ofFn x ++ List.ofFn y))) := by
  let L := offV a b l N
  let R := (scheme2 a b).setup.numCoins (l,N) - KS a b l N
  have he : (scheme2 a b).setup.numCoins (l,N) = (L+L)+R := by
    dsimp [L,R]
    have := setup_coins_le a b l N
    rw [off_KS] at this ⊢
    omega
  change coinAvg _ (fun cs => f (hdrS l N ++ (List.ofFn cs).take (KS a b l N))) = coinAvg L (fun x => coinAvg L (fun y => f (hdrS l N ++ List.ofFn x ++ List.ofFn y)))
  rw [he,R4.coinAvg_split]
  simp only [List.ofFn_fin_append,off_KS]
  have avgConst (x : Fin (L+L) → Bool) : coinAvg R (fun y : Fin R → Bool =>
      f (hdrS l N ++ ((List.ofFn x ++ List.ofFn y).take (L+L)))) = f (hdrS l N ++ List.ofFn x) := by
    simp only [List.take_left' (List.length_ofFn (f := x))]
    simp [coinAvg,Finset.card_univ,Fintype.card_fun]
  refine (congrArg (coinAvg (L+L)) (funext avgConst)).trans ?_
  rw [R4.coinAvg_split]
  simp only [List.ofFn_fin_append,List.append_assoc]

/-- Every string of exactly one matrix's packed length is its canonical encoding. -/
theorem repack {n m k : ℕ} (x : Fin (n*m*k) → Bool) :
    (cblocks k (matOfCoins n m (2^k) k (Nat.two_pow_pos _) (List.ofFn x))).flatten = List.ofFn x := by
  let pack (M : Fin n → Fin m → Fin (2^k)) (i : Fin (n*m*k)) : Bool :=
    ((cblocks k M).flatten)[i.val]'(by rw [cblocks_flat_len]; exact i.isLt)
  have hpack (M : Fin n → Fin m → Fin (2^k)) : List.ofFn (pack M) = (cblocks k M).flatten := by
    apply List.ext_getElem (by rw [List.length_ofFn,cblocks_flat_len])
    intro i hi hi'
    simp [pack]
  have left (M : Fin n → Fin m → Fin (2^k)) :
      matOfCoins n m (2^k) k (Nat.two_pow_pos _) (List.ofFn (pack M)) = M := by
    rw [hpack]; simpa using mat_of_cblocks (w := k) rfl (Nat.two_pow_pos _) M []
  have surj : Function.Surjective pack :=
    ((Fintype.bijective_iff_injective_and_card pack).mpr ⟨(show Function.LeftInverse (fun x => matOfCoins n m (2^k) k (Nat.two_pow_pos _) (List.ofFn x)) pack from left).injective, by
      simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul]; rw [show k*m*n=n*m*k by ring]⟩).2
  obtain ⟨M,rfl⟩ := surj x
  rw [left,hpack]

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_game -/
section

namespace PPADSIS.SubexpSIS.U6
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.SisP PPADSIS.SubexpSIS.Parse

abbrev Challenge (a b l N : ℕ) := Fin (nS a b l N) → Fin (mS a b l N) → Fin (2^lqS a b l N)

def packed {a b l N : ℕ} (M : Challenge a b l N) := (cblocks (lqS a b l N) M).flatten

def pairSetup {a b l N : ℕ} (M V : Challenge a b l N) := hdrS l N ++ packed M ++ packed V

theorem packed_len {a b l N : ℕ} (M : Challenge a b l N) : (packed M).length = offV a b l N :=
  cblocks_flat_len _ _

theorem pair_support {a b l N : ℕ} (M V : Challenge a b l N) :
    (scheme2 a b).setup.InSupport (l,N) (pairSetup M V) := setup_pair _ _ _ _ _ _ (packed_len M) (packed_len V)

private def packedMatrix (a b : ℕ) (q : ℕ × ℕ) (data : List Bool) : Mat :=
  gInv (lqS a b q.1 q.2) (matOfCoins (nS a b q.1 q.2) (mS a b q.1 q.2) _ (lqS a b q.1 q.2) (qS_pos a b q.1 q.2) data)

theorem pair_matrix {a b l N : ℕ} (M V : Challenge a b l N) :
    crsW a b (pairSetup M V) = gInv (lqS a b l N) M ∧ crsV a b (pairSetup M V) = gInv (lqS a b l N) V := by
  let crs := pairSetup M V
  have hln : crsLN crs = (l,N) := crsLN_support _ _ _ (pair_support M V)
  have hdata : crsBits crs = packed M ++ packed V := by
    unfold crs pairSetup hdrS
    rw [List.append_assoc (encStr (unary l) ++ encStr (unary N)), crsBits_hdr]
  have h := packed_len M
  have h' := packed_len V
  have enough (o : ℕ) (ho : o ≤ offV a b l N) : o+nS a b (crsLN crs).1 (crsLN crs).2 * mS a b (crsLN crs).1 (crsLN crs).2 *
      lqS a b (crsLN crs).1 (crsLN crs).2 ≤ (crsBits crs).length := by
    rw [hdata,hln,List.length_append,h,h']; change o+offV a b l N ≤ _; omega
  change crsW a b crs = _ ∧ crsV a b crs = _
  constructor
  · rw [crsW,crsM_eq 0 crs (enough _ (Nat.zero_le _))]
    change packedMatrix a b (crsLN crs) ((crsBits crs).drop 0) = _
    rw [hln,hdata,List.drop_zero]
    unfold packedMatrix
    exact congrArg (gInv (lqS a b l N)) (mat_of_cblocks (w := lqS a b l N) rfl (qS_pos a b l N) M (packed V))
  · rw [crsV,hln,crsM_eq _ crs (enough _ le_rfl)]
    change packedMatrix a b (crsLN crs) ((crsBits crs).drop (offV a b l N)) = _
    rw [hln,hdata,List.drop_left' h]
    unfold packedMatrix
    have he := mat_of_cblocks (w := lqS a b l N) rfl (qS_pos a b l N) V []
    rw [List.append_nil] at he
    exact congrArg (gInv (lqS a b l N)) he

def winU (U : UUSNARG) (l N : ℕ) (crs y : List Bool) : Prop :=
  ∃ C t s s', y = UUSNARG.encQuad C t s s' ∧ U.Admissible l N C ∧ t ≤ 2^C.p ∧
    U.verify crs (U.preprocess crs C) t s = true ∧ U.verify crs (U.preprocess crs C) t s' = true ∧ s ≠ s'

def winS {n m q : ℕ} (M : Fin n → Fin m → Fin q) (β : ℝ) (z : List Bool) : Prop :=
  ∃ u : Fin m → ℤ, z = encIntVec u ∧ IsSISSolution M β u

def betaS (a b l N : ℕ) : ℝ := (2 : ℝ) ^ (tP a b (l+1) N ^ a)
def rMax (a b l N : ℕ) := mS a b l N * (2*(lqS a b l N+1)+2)

theorem betaS_eq {a b : ℕ} (hb : 1 ≤ b) (N : ℕ → ℕ) (l : ℕ) :
    betaE ((a : ℝ)/b) (fun i => nS a b i (N i)) l = betaS a b l (N l) := by
  unfold betaE betaS
  rw [show ((nS a b l (N l) : ℕ) : ℝ)^((a : ℝ)/b) = (tP a b (l+1) (N l)^a : ℕ) from par_rpow hb _ _, Real.rpow_natCast]

theorem win_extract {a b l N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (M V : Challenge a b l N) (y : List Bool)
    (hy : winU (scheme2 a b) l N (pairSetup M V) y) :
    ∃ kind < 3, ∃ o ≤ ℓS a b l N, ∃ param ≤ max (ℓS a b l N) (L0 (dS a b l N)),
      let z := candidateCode a b (pairSetup M V) y kind o param
      z.length ≤ rMax a b l N ∧ winS (if kind = 2 then V else M) (betaS a b l N) z := by
  let crs := pairSetup M V
  obtain ⟨C,t,s,s',rfl,hC,_,hv,hv',hne⟩ := hy
  obtain ⟨hln,hd,_,hW,_,hwf,hL,hbound,_,_⟩ := ctx_facts hb l N C hC crs (pair_support M V)
  have ver {x : List Bool} (hx : (scheme2 a b).verify crs ((scheme2 a b).preprocess crs C) t x = true) :
      verBits (dS a b l N) (wS a b l N) C (crsW a b crs) (crsV a b crs) (BS a b l N) (ℓS a b l N) t x = true := by
    simpa only [scheme2_verify,scheme2_preprocess,scheme,hln,pBits_enc,rtcOf_parse] using hx
  have hB : 1 ≤ BS a b l N := (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (Sz_facts hd _).2.2.2.2.2)).trans hbound
  have hslen {x : List Bool} (hx : (scheme2 a b).verify crs ((scheme2 a b).preprocess crs C) t x = true) :
      x.length = ℓC a b crs := by
    have hf := (verBits_sound hd _ _ hW _ _ _ _ (ver hx)).1
    simp only [fmtOK,Bool.and_eq_true,decide_eq_true_eq] at hf
    simpa only [ℓC,hln] using hf.1.1.1
  obtain ⟨kind,hk,o,ho,p,hp,hn⟩ := extract_words hd hW (crsM_bin _ _) hB
    (fun h hh => (width_le C hwf h hh).trans_lt (by omega)) (ver hv) (ver hv') hne
  refine ⟨kind,hk,o,ho,p,hp,?_⟩
  let v := candidate (dS a b l N) (wS a b l N) (crsV a b crs) s s' kind o p
  have hz := candidateCode_quad crs C t s s' (hslen hv) (hslen hv') kind o p
  simp only [dC,wC,hln] at hz
  change _ = vecCode (mS a b l N) v at hz
  dsimp only
  rw [hz]
  have hbnd (j : ℕ) : (v j).natAbs ≤ 2^(tP a b (l+1) N^a) := by
    have hle : ((v j).natAbs : ℤ) ≤ (mC (dS a b l N)*(2*BS a b l N) : ℕ) := by rw [Int.natCast_natAbs]; exact hn.2.1 j
    exact (by exact_mod_cast hle : _ ≤ mC (dS a b l N)*(2*BS a b l N)).trans (par_extract ha _ _)
  constructor
  · unfold vecCode rMax
    apply (flatMap_len_le _ _ _ _).trans_eq (by rw [List.length_range])
    intro j _
    simp only [encInt,List.length_cons,Replay.encNat_len]
    have hh := Nat.size_le_size (hbnd j)
    rw [Nat.size_pow] at hh
    unfold lqS lqP
    omega
  · rw [vecCode_eq]
    refine ⟨_,rfl,sis_of_kernel (lqS_pos _ _) _ v ?_ hn.1 _ (fun j => by unfold betaS; exact_mod_cast hbnd j)⟩
    obtain ⟨hm,hvM⟩ := pair_matrix M V
    change crsW a b crs = _ at hm
    change crsV a b crs = _ at hvM
    have hkern : ∀ i < dS a b l N, ∑ j ∈ Finset.range (mS a b l N), (if kind = 2 then crsV a b crs else crsW a b crs) i j * v j = 0 := hn.2.2
    rw [hm,hvM] at hkern
    split_ifs with hs <;> simp only [hs,if_true,if_false] at hkern <;> exact hkern

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.R4_sadv -/
section

/-! # Corollary 4.8: the soundness adversaries `As_r` -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction Polynomial

variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z) (P Bp : ℕ[X])


/-- The trivial probabilistic circuit (no inputs, gates or outputs). -/
def trivPC : ProbCircuit := ⟨⟨0, [], []⟩, 0⟩


section T
variable (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)
  (hBp : ∀ lam (c : List Bool), c.length = P.eval lam →
    (encStr (datL KP (unary lam, crsC KP lam c, zC KP lam c))).length ≤ Bp.eval lam)
include hP hBp



end T


/-! ### The puzzle solvers `B_r` -/



section T2
variable (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)
  (hBp : ∀ lam (c : List Bool), c.length = P.eval lam →
    (encStr (datL KP (unary lam, crsC KP lam c, zC KP lam c))).length ≤ Bp.eval lam)
include hP hBp


end T2

end PPADSIS.SubexpSIS.R4

end

/-! ## Solutions.R4_l42 -/
section

/-! # Corollary 4.8: applying Lemma 4.2 to the soundness adversaries -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction Polynomial

variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z) (P Bp : ℕ[X])


section B
variable (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)
  (hBp : ∀ lam (c : List Bool), c.length = P.eval lam →
    (encStr (datL KP (unary lam, crsC KP lam c, zC KP lam c))).length ≤ Bp.eval lam)
include hP hBp


end B


/-! ### Sizes -/

theorem outs_le_size (C : Circuit) (h : C.WF) : C.outs.length ≤ C.size := by
  have hsub : C.outs.toFinset ⊆ Finset.range C.size := by
    intro o ho; rw [List.mem_toFinset] at ho; rw [Finset.mem_range]; unfold Circuit.size; exact h.2.1 o ho
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup h.2.2, Finset.card_range] at this

theorem parT_len (fs : List ℕ) : (parT fs).length = (fs.map (fun a => 2 * a + 1)).sum := by
  unfold parT; rw [List.length_reverse, List.length_flatMap]
  congr 1; apply List.map_congr_left; intro a _; simp [encStr, un, List.length_flatMap]; ring



theorem trivPC_ok (b : ℝ) (hb : 0 ≤ b) : trivPC.circ.WF ∧ (trivPC.circ.size : ℝ) ≤ b :=
  ⟨⟨fun k hk => by simp [trivPC] at hk, fun o ho => by simp [trivPC] at ho, List.nodup_nil⟩,
    by simp [trivPC, Circuit.size]; exact hb⟩




/-! ### Soundness advantages are negligible -/


section D
variable (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)
  (hBp : ∀ lam (c : List Bool), c.length = P.eval lam →
    (encStr (datL KP (unary lam, crsC KP lam c, zC KP lam c))).length ≤ Bp.eval lam)
include hP hBp


end D

end PPADSIS.SubexpSIS.R4

end

/-! ## Solutions.SP_prob -/
section

/-! # Probability bookkeeping and solution codes -/

namespace PPADSIS.SubexpSIS.SisP


theorem coinAvg_le_one (N : ℕ) (f : (Fin N → Bool) → ℝ) (h : ∀ c, f c ≤ 1) : coinAvg N f ≤ 1 := by
  unfold coinAvg
  rw [div_le_one (by positivity)]
  calc ∑ c, f c ≤ ∑ _c : Fin N → Bool, (1 : ℝ) := Finset.sum_le_sum (fun c _ => h c)
    _ = 2 ^ N := by simp [Finset.card_univ, Fintype.card_fun]

theorem coinAvg_mono (N : ℕ) (f g : (Fin N → Bool) → ℝ) (h : ∀ c, f c ≤ g c) : coinAvg N f ≤ coinAvg N g := by
  unfold coinAvg; exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun c _ => h c)) (by positivity)


open Classical in
theorem prob_term_nonneg (B : ProbCircuit) (x : List Bool) (E : List Bool → Prop) (c : Fin B.coins → Bool) :
    0 ≤ (match B.out x c with | some y => if E y then (1 : ℝ) else 0 | none => 0) := by
  split
  · split_ifs <;> norm_num
  · exact le_refl _

open Classical in
theorem prob_term_le_one (B : ProbCircuit) (x : List Bool) (E : List Bool → Prop) (c : Fin B.coins → Bool) :
    (match B.out x c with | some y => if E y then (1 : ℝ) else 0 | none => 0) ≤ 1 := by
  split
  · split_ifs <;> norm_num
  · norm_num


theorem prob_le_one (B : ProbCircuit) (x : List Bool) (E : List Bool → Prop) : B.prob x E ≤ 1 :=
  coinAvg_le_one _ _ (prob_term_le_one B x E)

/-! ### Codes of `{−1,0,1}` vectors -/





end PPADSIS.SubexpSIS.SisP

end

/-! ## Solutions.U6_solver -/
section

namespace PPADSIS.SubexpSIS.U6
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.SisP PPADSIS.SubexpSIS.R4 Finset

def xLen (a b l N : ℕ) := (matHead (nS a b l N) (mS a b l N) (lqS a b l N)).length +
  nS a b l N * mS a b l N * (lqS a b l N + 1)
def eLen (a b l N : ℕ) := (hdrS l N).length + offV a b l N + offV a b l N
def trailer (a b l N kind : ℕ) :=
  challengeAdvice (xLen a b l N) (matHead (nS a b l N) (mS a b l N) (lqS a b l N)).length
    (lqS a b l N) (nS a b l N * mS a b l N) (hdrS l N) (offV a b l N) (decide (kind=2))

def trailer2 (a b l N : ℕ) (P : ProbCircuit) (kind o p r : ℕ) := postAdvice (trailer a b l N kind)
    (xLen a b l N + offV a b l N) P.circ.outs.length kind o p r

noncomputable def solver (a b l N : ℕ) (P : ProbCircuit) (kind o p r : ℕ) := pipeP challengeMap_c (postMap_c a b) P
  (xLen a b l N) (offV a b l N) (eLen a b l N) r (trailer a b l N kind) (trailer2 a b l N P kind o p r)

theorem xLen_eq {a b l N : ℕ} (M : Challenge a b l N) : (encMat M).length = xLen a b l N := by
  have h : encMat M = matHead (nS a b l N) (mS a b l N) (lqS a b l N) ++ (cblocks (lqS a b l N+1) M).flatten := by
    simp only [encMat,matHead,cblocks,Nat.size_pow]
  rw [h,List.length_append,cblocks_flat_len]; rfl

theorem eLen_eq {a b l N : ℕ} (M V : Challenge a b l N) : (pairSetup M V).length = eLen a b l N := by
  simp only [pairSetup,eLen,List.length_append,packed_len]

def mixed {a b l N : ℕ} (M : Challenge a b l N) (other : List Bool) (kind : ℕ) :=
  crsPair (hdrS l N) (packed M) other (decide (kind=2))

theorem mixed_len {a b l N : ℕ} (M : Challenge a b l N) {other : List Bool} (ho : other.length = offV a b l N) (kind : ℕ) :
    (mixed M other kind).length = eLen a b l N := by
  unfold mixed crsPair; split <;> simp only [List.length_append,packed_len,ho,eLen]

theorem prepare_eq {a b l N : ℕ} (M : Challenge a b l N) (other : List Bool) (ho : other.length = offV a b l N) (kind : ℕ) :
    challengeMap (encMat M ++ other ++ trailer a b l N kind) = mixed M other kind := by
  simpa only [xLen_eq M,ho,trailer,mixed,packed] using challengeMap_eq (lqS a b l N) M (hdrS l N) other (decide (kind=2))

def padded (z : List Bool) (r : ℕ) := (z ++ R4.un r).take r

theorem padded_len (z : List Bool) (r : ℕ) : (padded z r).length = r := by simp [padded,R4.un]

theorem post_eval {a b l N : ℕ} (M : Challenge a b l N) (other : List Bool) (ho : other.length = offV a b l N)
    (P : ProbCircuit) (kind o p r : ℕ) (coins : List Bool) :
    let crs := mixed M other kind
    let y := P.circ.eval (crs ++ coins)
    postMap a b (y ++ (encMat M ++ other) ++ trailer2 a b l N P kind o p r) =
      padded (candidateCode a b crs y kind o p) r := by
  dsimp only
  have hl : (P.circ.eval (mixed M other kind ++ coins)).length = P.circ.outs.length := by simp [Circuit.eval]
  have hx : (encMat M ++ other).length = xLen a b l N + offV a b l N := by rw [List.length_append,xLen_eq,ho]
  simpa only [trailer2,hx,hl,prepare_eq M other ho kind,padded] using
    postMap_eq a b (P.circ.eval (mixed M other kind ++ coins)) (encMat M ++ other) (trailer a b l N kind) kind o p r

noncomputable def went (E : Prop) : ℝ := open Classical in if E then 1 else 0

noncomputable def trial {a b l N : ℕ} (M : Challenge a b l N) (crs : List Bool)
    (P : ProbCircuit) (kind o p r : ℕ) (cs : Fin P.coins → Bool) : ℝ :=
  let y := P.circ.eval (crs ++ List.ofFn cs)
  let z := candidateCode a b crs y kind o p
  went (z.length=r ∧ winS M (betaS a b l N) z)

theorem solver_prob {a b l N : ℕ} (M : Challenge a b l N) (P : ProbCircuit) (hP : P.circ.WF)
    (hn : P.circ.nIn = eLen a b l N + P.coins) (kind o p r : ℕ) :
    coinAvg (offV a b l N) (fun c => coinAvg P.coins (trial M (mixed M (List.ofFn c) kind) P kind o p r)) ≤
      (solver a b l N P kind o p r).prob (encMat M) (winS M (betaS a b l N)) := by
  classical
  unfold solver
  rw [pipeP_prob _ _ _ hP _ _ _ _ _ _ hn _ (xLen_eq M)
    (fun own hown => (prepare_eq M own hown kind ▸ mixed_len M hown kind))
    (fun own cs hown hcs => ?_)]
  · apply coinAvg_mono; intro own
    apply coinAvg_mono; intro cs
    rw [prepare_eq M _ List.length_ofFn kind,post_eval M _ List.length_ofFn]
    unfold trial went
    dsimp only
    split_ifs with h h' h'
    · rfl
    · exfalso
      exact h' (by simpa only [padded,List.take_left' h.1] using h.2)
    all_goals norm_num
  · rw [prepare_eq M own hown kind,post_eval M own hown,padded_len]

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_advantage -/
section

/-! Average the circuit reduction over both independent matrices and charge successful
state collisions to a finite set of extraction parameters and output lengths. -/
namespace PPADSIS.SubexpSIS.U6
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.SisP PPADSIS.SubexpSIS.R4 Finset Polynomial

noncomputable def matMean {a b l N : ℕ} (f : Challenge a b l N → ℝ) :=
  (∑ M, f M) / (((2^lqS a b l N : ℕ) : ℝ)^(nS a b l N * mS a b l N))

theorem mean_mono {a b l N : ℕ} {f g : Challenge a b l N → ℝ} (h : ∀ M, f M ≤ g M) :
    matMean f ≤ matMean g := div_le_div_of_nonneg_right (sum_le_sum (fun M _ => h M)) (by positivity)

theorem mean_sum {a b l N : ℕ} {ι : Type} [Fintype ι] (f : Challenge a b l N → ι → ℝ) :
    matMean (fun M => ∑ j, f M j) = ∑ j, matMean (fun M => f M j) := by
  unfold matMean; rw [sum_comm,sum_div]

theorem mean_swap {a b l N : ℕ} (f : Challenge a b l N → Challenge a b l N → ℝ) :
    matMean (fun M => matMean (f M)) = matMean (fun V => matMean (fun M => f M V)) := by
  unfold matMean; rw [← sum_div,← sum_div,sum_comm]

theorem packed_avg (a b l N : ℕ) (f : List Bool → ℝ) :
    coinAvg (offV a b l N) (fun cs => f (List.ofFn cs)) = matMean (fun M : Challenge a b l N => f (packed M)) := by
  refine Eq.trans ?_ (coin_uniform (n := nS a b l N) (m := mS a b l N) (w := lqS a b l N)
    (N := offV a b l N) rfl (qS_pos a b l N) le_rfl (fun M => f (packed M)))
  apply congrArg (coinAvg _)
  funext cs
  exact congrArg f (repack (n := nS a b l N) (m := mS a b l N) (k := lqS a b l N) cs).symm

theorem context_avg (a b l N : ℕ) (f : List Bool → ℝ) :
    coinAvg ((scheme2 a b).setup.numCoins (l,N)) (fun cs => f ((scheme2 a b).setup.run (l,N) (List.ofFn cs))) =
      matMean (fun M : Challenge a b l N => matMean (fun V => f (pairSetup M V))) := by
  rw [setup_avg,packed_avg a b l N (fun x => coinAvg _ (fun y => f (hdrS l N ++ x ++ List.ofFn y)))]
  apply congrArg matMean
  funext M
  exact packed_avg a b l N (fun y => f (hdrS l N ++ packed M ++ y))

abbrev Guess (a b l N : ℕ) := Fin 3 × Fin (ℓS a b l N+1) × Fin (max (ℓS a b l N) (L0 (dS a b l N))+1) × Fin (rMax a b l N+1)

noncomputable def probe {a b l N : ℕ} (P : ProbCircuit) (j : Guess a b l N) (M V : Challenge a b l N)
    (cs : Fin P.coins → Bool) : ℝ :=
  trial (if j.1.val=2 then V else M) (pairSetup M V) P j.1 j.2.1 j.2.2.1 j.2.2.2 cs

theorem probe_cover {a b l N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (P : ProbCircuit) (M V : Challenge a b l N)
    (cs : Fin P.coins → Bool) :
    went (winU (scheme2 a b) l N (pairSetup M V) (P.circ.eval (pairSetup M V ++ List.ofFn cs))) ≤
      ∑ j : Guess a b l N, probe P j M V cs := by
  classical
  have hnon (j : Guess a b l N) : 0 ≤ probe P j M V cs := by
    change 0 ≤ went _
    exact (show ∀ E : Prop, 0 ≤ went E by intro E; unfold went; split <;> norm_num) _
  by_cases hs : winU (scheme2 a b) l N (pairSetup M V) (P.circ.eval (pairSetup M V ++ List.ofFn cs))
  · obtain ⟨k,hk,o,ho,p,hp,hr,hw⟩ := win_extract ha hb M V _ hs
    let r := (candidateCode a b (pairSetup M V) (P.circ.eval (pairSetup M V ++ List.ofFn cs)) k o p).length
    let j : Guess a b l N := (⟨k,hk⟩,⟨o,by omega⟩,⟨p,by omega⟩,⟨r,Nat.lt_succ_of_le hr⟩)
    have hone : probe P j M V cs = 1 := if_pos ⟨rfl,hw⟩
    exact (show went _ ≤ probe P j M V cs by simp [went,hs,hone]).trans
      (single_le_sum (fun i _ => hnon i) (mem_univ j))
  · simp only [went,if_neg hs]
    exact sum_nonneg (fun j _ => hnon j)

theorem probe_le {a b l N : ℕ} (P : ProbCircuit) (hP : P.circ.WF) (hn : P.circ.nIn = eLen a b l N+P.coins)
    (j : Guess a b l N) :
    matMean (fun M => matMean (fun V => coinAvg P.coins (probe P j M V))) ≤
      matMean (fun M : Challenge a b l N => (solver a b l N P j.1 j.2.1 j.2.2.1 j.2.2.2).prob (encMat M) (winS M (betaS a b l N))) := by
  have h (M : Challenge a b l N) := solver_prob M P hP hn j.1 j.2.1 j.2.2.1 j.2.2.2
  have hm (M : Challenge a b l N) := packed_avg a b l N (fun y => coinAvg P.coins (trial M (mixed M y j.1) P j.1 j.2.1 j.2.2.1 j.2.2.2))
  have expand (M V : Challenge a b l N) : probe P j M V = trial (if j.1.val=2 then V else M) (pairSetup M V) P j.1 j.2.1 j.2.2.1 j.2.2.2 := rfl
  by_cases hj : j.1.val=2
  · rw [mean_swap (fun M V => coinAvg P.coins (probe P j M V))]
    apply mean_mono; intro M
    simpa [expand,hj,mixed,crsPair,pairSetup] using ((hm M).symm.le.trans (h M))
  · apply mean_mono; intro M
    simpa [expand,hj,mixed,crsPair,pairSetup] using ((hm M).symm.le.trans (h M))

noncomputable def countG (a b l N : ℕ) := Fintype.card (Guess a b l N)

theorem uniq_bound {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (l : ℕ) (N : ℕ[X]) (A : Adversary) (δ : ℝ) (hδ : 0 ≤ δ)
    (hWF : (A l (eLen a b l (N.eval l))).circ.WF)
    (hsolver : let n := N.eval l
      let P := A l (eLen a b l n)
      P.circ.nIn = eLen a b l n + P.coins → ∀ j : Guess a b l n,
        matMean (fun M : Challenge a b l n => (solver a b l n P j.1 j.2.1 j.2.2.1 j.2.2.2).prob (encMat M)
          (winS M (betaS a b l n))) ≤ δ) :
    (scheme2 a b).uniqAdv N A l ≤ countG a b l (N.eval l) * δ := by
  classical
  let n := N.eval l
  let P := A l (eLen a b l n)
  change coinAvg _ (fun cs => A.prob l _ (winU (scheme2 a b) l n _)) ≤ _
  rw [context_avg a b l n (fun crs => A.prob l crs (winU (scheme2 a b) l n crs))]
  simp only [Adversary.prob,eLen_eq]
  by_cases hn : P.circ.nIn = eLen a b l n + P.coins
  · have hpoint (M V : Challenge a b l n) :
        P.prob (pairSetup M V) (winU (scheme2 a b) l n (pairSetup M V)) ≤
          ∑ j : Guess a b l n, coinAvg P.coins (probe P j M V) := by
      rw [prob_run _ _ _ (by rwa [eLen_eq])]
      refine (coinAvg_mono _ _ _ (probe_cover ha hb P M V)).trans_eq ?_
      unfold coinAvg
      rw [sum_comm,sum_div]
    calc _ ≤ matMean (fun M => matMean (fun V => ∑ j : Guess a b l n, coinAvg P.coins (probe P j M V))) :=
            mean_mono (fun M => mean_mono (hpoint M))
         _ = ∑ j : Guess a b l n, matMean (fun M => matMean (fun V => coinAvg P.coins (probe P j M V))) := by
            simp_rw [mean_sum]
         _ ≤ ∑ _j : Guess a b l n, δ := sum_le_sum (fun j _ => (probe_le P hWF hn j).trans (hsolver hn j))
         _ = _ := by simp [countG,n]
  · have he (M V : Challenge a b l n) : P.prob (pairSetup M V) (winU (scheme2 a b) l n (pairSetup M V)) = 0 :=
      prob_fail _ _ _ (by rwa [eLen_eq])
    change matMean (fun M => matMean (fun V => P.prob (pairSetup M V) _)) ≤ _
    simp only [he,matMean,sum_const_zero,zero_div]
    positivity

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_cost -/
section

namespace PPADSIS.SubexpSIS.U6
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.SisP PPADSIS.SubexpSIS.R4 Polynomial

private theorem bounded_add {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun l => f l + g l) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  exact ⟨_,fun l => pb_fin (by omega) (pbA (by omega : 1 ≤ l+2) (by simpa using hi l : f l ≤ 1*(l+2)^i)
    (by simpa using hj l : g l ≤ 1*(l+2)^j))⟩

private theorem bounded_mul {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun l => f l * g l) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  exact ⟨i+j,fun l => by rw [pow_add]; exact Nat.mul_le_mul (hi l) (hj l)⟩

private theorem bounded_const (n : ℕ) : PolyBounded (fun _ => n) :=
  ⟨n,fun l => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ l+2) n)⟩

private theorem bounded_mono {f g : ℕ → ℕ} (hf : ∀ l, f l ≤ g l) (hg : PolyBounded g) : PolyBounded f := by
  obtain ⟨j,hj⟩ := hg
  exact ⟨j,fun l => (hf l).trans (hj l)⟩


def overhead (a b l n : ℕ) :=
  xLen a b l n + offV a b l n + eLen a b l n + (hdrS l n).length +
  (matHead (nS a b l n) (mS a b l n) (lqS a b l n)).length +
  lqS a b l n + nS a b l n*mS a b l n + ℓS a b l n + L0 (dS a b l n) + rMax a b l n + 10

theorem overhead_pb {a b : ℕ} (hb : 1 ≤ b) (N : ℕ[X]) :
    PolyBounded (fun l => overhead a b l (N.eval l)) := by
  let v := fun l => N.eval l
  have hd := poly_diag N (dS_pb a b)
  have hell := poly_diag N (ℓS_pb (a := a) hb)
  have hn : PolyBounded (fun l => nS a b l (v l)) := bounded_mono (g := fun l => dS a b l (v l))
    (fun l => Nat.le_mul_of_pos_right _ (lqS_pos _ _)) hd
  have hk : PolyBounded (fun l => lqS a b l (v l)) := bounded_mono (g := fun l => dS a b l (v l))
    (fun l => Nat.le_mul_of_pos_left _ (show 0 < nS a b l (v l) by unfold nS nP; exact pow_pos (tP_pos _ _) _)) hd
  have hL : PolyBounded (fun l => L0 (dS a b l (v l))) := by unfold L0; exact (bounded_mul (bounded_mul (bounded_const 2) hd) hd)
  have hm : PolyBounded (fun l => mS a b l (v l)) := by unfold mS mC; exact (bounded_mul hL hd)
  have hOff : PolyBounded (fun l => offV a b l (v l)) := by unfold offV; exact (bounded_mul (bounded_mul hn hm) hk)
  have hl : PolyBounded (fun l : ℕ => l) := ⟨1,fun l => by simp⟩
  have hv : PolyBounded v := Compile.poly_bound N
  have hHdr : PolyBounded (fun l => (hdrS l (v l)).length) := by
    simp only [hdrS,List.length_append,encStr_len,unary,List.length_replicate]; exact (bounded_add (bounded_add (bounded_mul (bounded_const 2) hl) (bounded_const 1)) (bounded_add (bounded_mul (bounded_const 2) hv) (bounded_const 1)))
  have hHead : PolyBounded (fun l => (matHead (nS a b l (v l)) (mS a b l (v l)) (lqS a b l (v l))).length) := by
    apply bounded_mono (g := fun l => (2*nS a b l (v l)+1)+(2*mS a b l (v l)+1)+(2*(lqS a b l (v l)+1)+1))
    · intro l
      simp only [matHead,List.length_append]
      apply Nat.add_le_add (Nat.add_le_add (encNat_le _) (encNat_le _))
      rw [Replay.encNat_len,Nat.size_pow]
    · exact (bounded_add (bounded_add (bounded_add (bounded_mul (bounded_const 2) hn) (bounded_const 1)) (bounded_add (bounded_mul (bounded_const 2) hm) (bounded_const 1))) (bounded_add (bounded_mul (bounded_const 2) (bounded_add hk (bounded_const 1))) (bounded_const 1)))
  have hx : PolyBounded (fun l => xLen a b l (v l)) := by unfold xLen; exact (bounded_add hHead (bounded_mul (bounded_mul hn hm) (bounded_add hk (bounded_const 1))))
  have he : PolyBounded (fun l => eLen a b l (v l)) := by unfold eLen; exact (bounded_add (bounded_add hHdr hOff) hOff)
  have hr : PolyBounded (fun l => rMax a b l (v l)) := by unfold rMax; exact (bounded_mul hm (bounded_add (bounded_mul (bounded_const 2) (bounded_add hk (bounded_const 1))) (bounded_const 2)))
  unfold overhead
  exact (bounded_add (bounded_add (bounded_add (bounded_add (bounded_add (bounded_add (bounded_add (bounded_add (bounded_add (bounded_add hx hOff) he) hHdr) hHead) hk) (bounded_mul hn hm)) hell) hL) hr) (bounded_const 10))

theorem guesses_pb {a b : ℕ} (hb : 1 ≤ b) (N : ℕ[X]) : PolyBounded (fun l => countG a b l (N.eval l)) := by
  obtain ⟨k,hk⟩ := overhead_pb (a := a) hb N
  refine ⟨4*k,fun l => ?_⟩
  let n := N.eval l
  let B := overhead a b l n
  have hB : B ≤ (l+2)^k := hk l
  have hg : 3 ≤ B ∧ ℓS a b l n + 1 ≤ B ∧ max (ℓS a b l n) (L0 (dS a b l n))+1 ≤ B ∧ rMax a b l n+1 ≤ B := by
    dsimp [B,overhead]; omega
  change countG a b l n ≤ _
  simp only [countG,Guess,Fintype.card_prod,Fintype.card_fin]
  calc _ ≤ B*(B*(B*B)) := Nat.mul_le_mul hg.1 (Nat.mul_le_mul hg.2.1 (Nat.mul_le_mul hg.2.2.1 hg.2.2.2))
       _ = B^4 := by ring
       _ ≤ ((l+2)^k)^4 := Nat.pow_le_pow_left hB _
       _ = _ := by rw [← pow_mul,Nat.mul_comm k 4]

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.U6_budget -/
section

namespace PPADSIS.SubexpSIS.U6
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.SisP PPADSIS.SubexpSIS.R4 Polynomial

theorem solver_budget {a b : ℕ} (hb : 1 ≤ b) (N : ℕ[X]) (cA : ℕ) :
    ∃ K : ℕ, ∀ l (P : ProbCircuit) (j : Guess a b l (N.eval l)),
      P.circ.WF → P.circ.nIn = eLen a b l (N.eval l) + P.coins →
      (P.circ.size : ℝ) ≤ ((l : ℝ)+2)^cA * 2^max l 1 →
      let S := solver a b l (N.eval l) P j.1 j.2.1 j.2.2.1 j.2.2.2
      S.circ.WF ∧ S.circ.size ≤ 2^((l+2)*K) := by
  obtain ⟨k,hk⟩ := overhead_pb (a := a) hb N
  obtain ⟨c,hc⟩ := pipe_spec challengeMap_c (postMap_c a b)
  let M := k+cA+1
  refine ⟨(600+M)*c+M+1,fun l P j hWF hn hsize => ?_⟩
  let n := N.eval l
  let B := overhead a b l n
  let X := 2^(l+2)
  have hX : 2 ≤ X := Nat.le_self_pow (by omega) 2
  have hbase : l+2 ≤ X := Nat.lt_two_pow_self.le
  have hB : B ≤ X^M := (hk l).trans ((Nat.pow_le_pow_left hbase k).trans (Nat.pow_le_pow_right (by omega) (by dsimp [M]; omega)))
  have hs : P.circ.size ≤ X^M := by
    have ht : P.circ.size ≤ (l+2)^cA*2^max l 1 := by exact_mod_cast hsize
    calc _ ≤ _ := ht
         _ ≤ X^cA*X := Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) (Nat.pow_le_pow_right (by decide) (by omega))
         _ = X^(cA+1) := (pow_succ _ _).symm
         _ ≤ _ := Nat.pow_le_pow_right (by omega) (by dsimp [M]; omega)
  let T := trailer a b l n j.1
  let T' := trailer2 a b l n P j.1 j.2.1 j.2.2.1 j.2.2.2
  have hout := R4.outs_le_size P.circ hWF
  have hcoins : P.coins ≤ P.circ.size := by have : P.circ.nIn ≤ P.circ.size := by simp [Circuit.size]
                                            omega
  have hfields : xLen a b l n ≤ B ∧ offV a b l n ≤ B ∧ eLen a b l n ≤ B ∧
      (hdrS l n).length ≤ B ∧ (matHead (nS a b l n) (mS a b l n) (lqS a b l n)).length ≤ B ∧
      lqS a b l n ≤ B ∧ nS a b l n*mS a b l n ≤ B ∧ ℓS a b l n ≤ B ∧
      max (ℓS a b l n) (L0 (dS a b l n)) ≤ B ∧ rMax a b l n ≤ B ∧ 10 ≤ B := by dsimp [B,overhead]; omega
  have hside : (if decide (j.1.val = 2) then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  have ht : T.length ≤ 25*B := by
    simp only [T,trailer,challengeAdvice,List.length_append,parT_len,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  have hj0 := j.1.isLt
  have hj1 := j.2.1.isLt
  have hj2 := j.2.2.1.isLt
  have hj3 := j.2.2.2.isLt
  change j.2.1.val < ℓS a b l n+1 at hj1
  change j.2.2.1.val < max (ℓS a b l n) (L0 (dS a b l n))+1 at hj2
  change j.2.2.2.val < rMax a b l n+1 at hj3
  have ht' : T'.length ≤ 100*B+2*P.circ.size := by
    change (T ++ parT [P.circ.outs.length,xLen a b l n + offV a b l n + T.length,j.1,j.2.1,j.2.2.1,j.2.2.2]).length ≤ _
    simp only [List.length_append,parT_len,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨hw,-,-,hsz,-⟩ := hc P.circ (xLen a b l n + offV a b l n) (eLen a b l n) P.coins P.circ.outs.length
    j.2.2.2 T T' hWF hn rfl
  refine ⟨hw,hsz.trans ?_⟩
  have hterm : xLen a b l n + offV a b l n + P.coins + eLen a b l n + P.circ.outs.length + j.2.2.2.val + T.length + T'.length + 2 ≤ 600*X^M := by omega
  have hpow := Nat.pow_le_pow_left (pb_fin hX hterm) c
  rw [← pow_mul] at hpow
  have hsum := pbA (show 1 ≤ X by omega) (by simpa using hs : P.circ.size ≤ 1*X^M) (by simpa using hpow : _ ≤ 1*X^((600+M)*c))
  rw [pow_mul 2 (l+2)]
  change _ ≤ X^((600+M)*c+M+1)
  rw [pow_succ]
  calc _ ≤ _ := hsum
       _ ≤ _ := by rw [Nat.add_comm M, Nat.mul_comm]; gcongr

theorem sis_budget {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {ν : ℝ} (hν : 4*((a:ℝ)/b)/5 < ν) (K : ℕ) :
    ∃ L : ℕ, ∀ l ≥ L, ∀ n, ((2^((l+2)*K) : ℕ) : ℝ) ≤ (2 : ℝ)^((nS a b l n : ℝ)^ν) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hdiv : 4*(a:ℝ)/5 < ν*b := (div_lt_iff₀ hb').mp (by simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hν)
  have hr : 0 < 2*b*ν-1 := by nlinarith
  have hν' : 0 ≤ ν := le_trans (by positivity) hν.le
  obtain ⟨Y,hY⟩ := Filter.eventually_atTop.1 ((tendsto_rpow_atTop hr).eventually_ge_atTop (K : ℝ))
  refine ⟨⌈Y⌉₊,fun l hl n => ?_⟩
  let x := (l:ℝ)+2
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : Y ≤ x := (Nat.ceil_le.1 hl).trans (by dsimp [x]; linarith)
  have ht : x^2 ≤ (tP a b (l+1) n : ℝ) := by
    dsimp [x]
    exact_mod_cast ((Nat.pow_le_pow_left (show l+2 ≤ l+1+n+2 by omega) 2).trans (tP_ge (a := a) (b := b) _ _))
  have hn : x^(2*(b:ℝ)*ν) ≤ (nS a b l n : ℝ)^ν := by
    rw [Real.rpow_mul hx.le,Real.rpow_mul hx.le,Real.rpow_natCast]
    change _ ≤ ((tP a b (l+1) n ^ b : ℕ) : ℝ)^ν
    push_cast
    exact Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by positivity) (by simpa using ht) _) hν'
  push_cast
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  calc x*K ≤ x*x^(2*b*ν-1) := mul_le_mul_of_nonneg_left (hY x hy) hx.le
       _ = x^(2*b*ν) := by nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; congr 1; ring
       _ ≤ _ := hn

end PPADSIS.SubexpSIS.U6

end

/-! ## Solutions.R4_negl -/
section

/-! # Negligible functions: sums and polynomial multiples -/

namespace PPADSIS.SubexpSIS.R4
open PPADSIS.SubexpSIS


theorem negl_mul_poly {δ : ℕ → ℝ} (h : Negligible δ) (q : ℕ → ℝ) (hq0 : ∀ l, 0 ≤ q l) (d : ℕ)
    (hq : ∀ l, q l ≤ ((l : ℝ) + 2) ^ d) : Negligible (fun l => q l * δ l) := by
  refine ⟨fun l => mul_nonneg (hq0 l) (h.1 l), fun c hc => ?_⟩
  obtain ⟨l1, h1⟩ := h.2 (c + d + 1) (by linarith)
  refine ⟨l1 + 2 ^ d + 2, fun l hl => ?_⟩
  have h2d := Nat.one_le_two_pow (n := d)
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
  have hlpos : (0 : ℝ) < l := by linarith
  have hd : ((l : ℝ) + 2) ^ d ≤ (l : ℝ) ^ (d + 1) := by
    have a1 : (l : ℝ) + 2 ≤ 2 * l := by linarith
    have a2 : ((2 : ℝ) ^ d) ≤ l := by exact_mod_cast (show 2 ^ d ≤ l by omega)
    calc ((l : ℝ) + 2) ^ d ≤ (2 * (l : ℝ)) ^ d := pow_le_pow_left₀ (by linarith) a1 d
      _ = 2 ^ d * (l : ℝ) ^ d := by rw [mul_pow]
      _ ≤ (l : ℝ) * (l : ℝ) ^ d := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ = (l : ℝ) ^ (d + 1) := by ring
  have hδ := h1 l (by omega)
  have e : (l : ℝ) ^ (-c) = (l : ℝ) ^ ((d : ℝ) + 1) * (l : ℝ) ^ (-(c + d + 1)) := by
    rw [← Real.rpow_add hlpos]; congr 1; ring
  rw [e]
  have e2 : (l : ℝ) ^ ((d : ℝ) + 1) = (l : ℝ) ^ (d + 1) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  rw [e2]
  exact mul_le_mul ((hq l).trans hd) hδ (h.1 l) (by positivity)

end PPADSIS.SubexpSIS.R4

end

/-! ## Solutions.U6_security -/
section

namespace PPADSIS.SubexpSIS.U6
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.SisP PPADSIS.SubexpSIS.R4 Polynomial

theorem quantitative_unique {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {ν : ℝ} (hν : 4*((a:ℝ)/b)/5 < ν)
    (h77 : Assumption77 ((a:ℝ)/b) ν) (N : ℕ[X]) (c : ℕ) :
    ∃ δ : ℕ → ℝ, Negligible δ ∧ (scheme2 a b).StateUnique
      (fun l => ((l:ℝ)+2)^c * 2^(scheme2 a b).H l) δ N := by
  have hb : 1 ≤ b := by omega
  let n := fun l => nS a b l (N.eval l)
  let m := fun l => mS a b l (N.eval l)
  let q := fun l => 2^lqS a b l (N.eval l)
  obtain ⟨hpar,hmod⟩ := sis_regime ha hab N
  obtain ⟨δ,hδ,hS⟩ := h77 n m q hpar hmod
  obtain ⟨K,hK⟩ := solver_budget (a := a) hb N c
  obtain ⟨L,hL⟩ := sis_budget ha hb hν K
  let G := fun l => (countG a b l (N.eval l) : ℝ)
  obtain ⟨k,hk⟩ := guesses_pb (a := a) hb N
  have hG : Negligible (fun l => G l * δ l) := negl_mul_poly hδ G (fun _ => Nat.cast_nonneg _) k
    (fun l => by dsimp [G]; exact_mod_cast hk l)
  refine ⟨fun l => if L ≤ l then G l*δ l else 1, ⟨fun l => ?_,fun z hz => ?_⟩,fun A hA l => ?_⟩
  · dsimp only; split <;> first | exact hG.1 l | norm_num
  · obtain ⟨s,hs⟩ := hG.2 z hz
    exact ⟨max s L,fun l hl => by dsimp only; rw [if_pos (by omega : L ≤ l)]; exact hs l (by omega)⟩
  dsimp only
  by_cases hl : L ≤ l
  · rw [if_pos hl]
    let v := N.eval l
    let P := A l (eLen a b l v)
    obtain ⟨hW,hsize⟩ := hA l (eLen a b l v)
    apply uniq_bound ha hb l N A (δ l) (hδ.1 l) hW
    dsimp only
    intro hn j
    let S := solver a b l v P j.1 j.2.1 j.2.2.1 j.2.2.2
    obtain ⟨hSW,hSS⟩ := hK l P j hW hn hsize
    let B : Adversary := fun t _ => if t=l then S else trivPC
    have hB : B.SizeLE (fun t => (2:ℝ)^((n t:ℝ)^ν)) := by
      intro t u
      by_cases ht : t=l
      · subst t
        simp only [B,if_true]
        exact ⟨hSW,(show (S.circ.size:ℝ) ≤ (2^((l+2)*K):ℕ) by exact_mod_cast hSS).trans (hL l hl v)⟩
      · simp only [B,ht,if_false]
        exact trivPC_ok _ (by positivity)
    have h := hS B hB l
    apply le_trans ?_ h
    apply le_of_eq
    unfold sisAdvantage matMean
    congr 1
    apply Finset.sum_congr rfl
    intro M _
    simp only [Adversary.prob,B,if_true,n,betaS_eq hb (fun i => N.eval i) l]
    rfl
  · rw [if_neg hl]
    exact coinAvg_le_one _ _ (fun _ => prob_le_one _ _ _)

theorem corollary_6_16_checked (e ν : ℚ) (he₀ : 0 < e) (he₁ : e < 5 / 9) (hν₀ : 4 * e / 5 < ν)
    (_hν₁ : ν < 1 - e) (h77 : Assumption77 (e : ℝ) (ν : ℝ)) :
    ∃ U : UUSNARG, U.IsUUSNARG ∧ (∀ lam, U.H lam = max lam 1) ∧
      ∀ (N : ℕ[X]) (c : ℕ), ∃ δ : ℕ → ℝ, Negligible δ ∧
        U.StateUnique (fun lam => ((lam : ℝ) + 2) ^ c * 2 ^ U.H lam) δ N := by
  obtain ⟨a,b,hb,hab,he⟩ := e_split e he₀ (by linarith)
  have ha : 1 ≤ a := by
    by_contra! hh
    have ha0 : a=0 := by omega
    have hepos : (0:ℝ) < e := by exact_mod_cast he₀
    simp [ha0] at he
    linarith
  have hν : 4*(e:ℝ)/5 < (ν:ℝ) := by exact_mod_cast hν₀
  rw [he] at hν h77
  exact ⟨scheme2 a b,scheme2_isUUSNARG hb,fun _ => rfl,quantitative_unique ha hab hν h77⟩

end PPADSIS.SubexpSIS.U6

end

open Polynomial PPADSIS.SubexpSIS in
theorem solution (e ν : ℚ) (he₀ : 0 < e) (he₁ : e < 5 / 9) (hν₀ : 4 * e / 5 < ν)
    (hν₁ : ν < 1 - e) (h77 : Assumption77 (e : ℝ) (ν : ℝ)) :
    ∃ U : UUSNARG, U.IsUUSNARG ∧ (∀ lam, U.H lam = max lam 1) ∧
      ∀ (N : ℕ[X]) (c : ℕ), ∃ δ : ℕ → ℝ, Negligible δ ∧
        U.StateUnique (fun lam => ((lam : ℝ) + 2) ^ c * 2 ^ U.H lam) δ N :=
  U6.corollary_6_16_checked e ν he₀ he₁ hν₀ hν₁ h77
