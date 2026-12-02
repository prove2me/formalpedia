-- Prove2me | solution 1 for AffineSystemMixedBudget.mixed_budget
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T11:08:17.725954+00:00
-- url     : https://prove2.me/submissions/fbe0670d-bba5-4b79-9ab1-43ec756ec2a5

import Definitions.hex_73.hex_a0.Def_AffineSystemMixedBudget
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

-- Source module: MixedBranchBase
noncomputable section
open scoped BigOperators
namespace AffineSystemMixedBudget
open MvPolynomial

variable {n p c : ℕ}

def liftActual (f : Poly n) : CertPoly n p c := rename Sum.inl f

def genMap (raw : Fin p → Poly n) (cls : Fin c → Clause n) : CertPoly n p c →+* Poly n :=
  eval₂Hom C (fun v => match v with
    | .inl i => X i | .inr (.inl j) => raw j
    | .inr (.inr (.inl j)) => violation (cls j) | .inr (.inr (.inr i)) => booleanAxiom i)

def nulMap : CertPoly n p c →+* Poly n := eval₂Hom C (fun v => match v with | .inl i => X i | .inr _ => 0)

@[simp] theorem genMap_lift (raw : Fin p → Poly n) (cls : Fin c → Clause n) (q : Poly n) :
    genMap raw cls (liftActual q) = q := by
  unfold liftActual genMap
  rw [eval₂Hom_rename]
  change eval₂ C X q = q
  exact eval₂_eta q

@[simp] theorem nulMap_ph (v : Placeholder p c n) : nulMap (placeholderVariable v) = (0 : Poly n) := by
  simp [nulMap, placeholderVariable, eval₂Hom_X']

@[simp] theorem genMap_raw (raw : Fin p → Poly n) (cls : Fin c → Clause n) (j : Fin p) :
    genMap raw cls (placeholderVariable (.inl j)) = raw j := by
  simp [genMap, placeholderVariable, eval₂Hom_X']
@[simp] theorem genMap_clause (raw : Fin p → Poly n) (cls : Fin c → Clause n) (j : Fin c) :
    genMap raw cls (placeholderVariable (.inr (.inl j))) = violation (cls j) := by
  simp [genMap, placeholderVariable, eval₂Hom_X']
@[simp] theorem genMap_bool (raw : Fin p → Poly n) (cls : Fin c → Clause n) (i : Fin n) :
    genMap raw cls (placeholderVariable (.inr (.inr i))) = booleanAxiom i := by
  simp [genMap, placeholderVariable, eval₂Hom_X']

theorem linearZero : PlaceholderLinear (0 : CertPoly n p c) := by
  refine ⟨fun _ => 0, ?_⟩; simp [placeholderLinear]

theorem linearVar (v : Placeholder p c n) : PlaceholderLinear (placeholderVariable v) := by
  classical
  refine ⟨fun w => if w = v then 1 else 0, ?_⟩; simp [placeholderLinear, placeholderVariable]

theorem linearPlus {f g : CertPoly n p c} (hf : PlaceholderLinear f) (hg : PlaceholderLinear g) :
    PlaceholderLinear (f + g) := by
  classical
  obtain ⟨a, rfl⟩ := hf; obtain ⟨b, rfl⟩ := hg
  refine ⟨fun i => a i + b i, ?_⟩; simp [placeholderLinear, add_mul, Finset.sum_add_distrib]

theorem linearTimes (q : Poly n) {f : CertPoly n p c} (hf : PlaceholderLinear f) :
    PlaceholderLinear (liftActual q * f) := by
  obtain ⟨a, rfl⟩ := hf
  refine ⟨fun i => q * a i, ?_⟩
  simp only [placeholderLinear, liftActual, map_mul, Finset.mul_sum, mul_assoc]

theorem linearNull {f : CertPoly n p c} (hf : PlaceholderLinear f) : setAllPlaceholdersZero f = 0 := by
  obtain ⟨a, rfl⟩ := hf
  change nulMap (placeholderLinear a) = 0
  simp [placeholderLinear]

theorem f2cases (x : F2) : x = 0 ∨ x = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x

def matchBit (a : Fin n → Bool) (i : Fin n) : Poly n := if a i then X i else 1 + X i

def deltaSet (s : Finset (Fin n)) (a : Fin n → Bool) : Poly n := ∏ i ∈ s, matchBit a i

def bitsOf (s : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∈ s)

theorem deltaPartition (u : Finset (Fin n)) : ∑ s ∈ u.powerset, deltaSet u (bitsOf s) = 1 := by
  classical
  have hterm (s : Finset (Fin n)) (hs : s ∈ u.powerset) : deltaSet u (bitsOf s) =
      (∏ i ∈ s, (X i : Poly n)) * ∏ i ∈ u \ s, (1 + X i : Poly n) := by
    have hsub := Finset.mem_powerset.mp hs
    have h1 : u.filter (fun i => i ∈ s) = s := by ext i; simp; exact fun h => hsub h
    have h2 : u.filter (fun i => i ∉ s) = u \ s := by ext i; simp
    unfold deltaSet matchBit bitsOf
    simp only [Bool.decide_coe, decide_eq_true_eq]
    rw [Finset.prod_ite, h1, h2]
  rw [Finset.sum_congr rfl hterm, ← Finset.prod_add (fun i : Fin n => (X i : Poly n)) (fun i => 1 + X i)]
  have hx (i : Fin n) : (X i : Poly n) + (1 + X i) = 1 := by
    rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  simp [hx]

theorem matchBit_degree (a : Fin n → Bool) (i : Fin n) : (matchBit a i).totalDegree ≤ 1 := by
  unfold matchBit; split
  · simp
  · exact (totalDegree_add 1 _).trans (by simp)

theorem matchBit_mul (a : Fin n → Bool) (i : Fin n) :
    matchBit a i * (X i + C (boolValue (a i))) = booleanAxiom i := by
  cases e : a i <;> simp [matchBit, boolValue, e, booleanAxiom] <;> ring

theorem deltaSet_degree (s : Finset (Fin n)) (a : Fin n → Bool) : (deltaSet s a).totalDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deltaSet]
  | @insert i s hi ih =>
    simp only [deltaSet, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact (totalDegree_mul _ _).trans (by have h := matchBit_degree a i; unfold deltaSet at ih; omega)

end AffineSystemMixedBudget

-- Source module: MixedClauseBranch
noncomputable section
open scoped BigOperators
namespace AffineSystemMixedBudget
open MvPolynomial
variable {n p c : ℕ}

theorem evalBool_prod_clause (C : Clause n) (a : Fin n → Bool) :
    evalBool (violation C) a = ∏ l ∈ C, evalBool (falseLiteral l) a := by
  let ev := eval₂Hom (RingHom.id F2) (fun i => boolValue (a i))
  change ev (∏ l ∈ C, falseLiteral l) = ∏ l ∈ C, ev (falseLiteral l)
  rw [map_prod]

theorem clause_bad_literal {cls : Clause n} {a : Fin n → Bool}
    (h : evalBool (violation cls) a ≠ 0) (l : Literal n) (hl : l ∈ cls) : l.2 = !(a l.1) := by
  rw [evalBool_prod_clause] at h
  have e := Finset.prod_ne_zero_iff.mp h l hl
  rcases l with ⟨i,s⟩
  by_contra hc
  cases s <;> cases hi : a i <;>
    simp_all [falseLiteral, evalBool, boolValue, CharTwo.add_self_eq_zero]

theorem violation_bad (cls : Clause n) (a : Fin n → Bool) (h : evalBool (violation cls) a ≠ 0) :
    violation cls = deltaSet (cls.image Prod.fst) a := by
  classical
  let f (i : Fin n) : Literal n := (i, !(a i))
  have himg : (cls.image Prod.fst).image f = cls := by
    ext l; constructor
    · intro hl
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨l, hmem, rfl⟩ := Finset.mem_image.mp hi
      have eq : f l.1 = l := Prod.ext rfl (clause_bad_literal h l hmem).symm
      simpa only [eq] using hmem
    · intro hl
      exact Finset.mem_image.mpr ⟨l.1, Finset.mem_image_of_mem _ hl, Prod.ext rfl (clause_bad_literal h l hl).symm⟩
  have hi : Set.InjOn f ↑(cls.image Prod.fst) := fun i _ j _ hij => congrArg Prod.fst hij
  unfold violation deltaSet
  conv_lhs => rw [← himg, Finset.prod_image hi]
  apply Finset.prod_congr rfl
  intro i _; cases ha : a i <;> simp [f, falseLiteral, matchBit, ha]

def clauseCert (u : Finset (Fin n)) (a : Fin n → Bool) (cls : Fin c → Clause n) (j : Fin c) :
    CertPoly n p c := liftActual (deltaSet (u \ (cls j).image Prod.fst) a) * placeholderVariable (.inr (.inl j))

theorem clauseCert_spec (raw : Fin p → Poly n) (cls : Fin c → Clause n) (u : Finset (Fin n))
    (a : Fin n → Bool) (j : Fin c) (hs : ClausesSupportedOn u cls) (h : evalBool (violation (cls j)) a ≠ 0) :
    PlaceholderLinear (clauseCert (p:=p) u a cls j) ∧
    genMap raw cls (clauseCert u a cls j) = deltaSet u a ∧
    (clauseCert (p:=p) u a cls j).totalDegree ≤ u.card + 1 := by
  classical
  have hsub : (cls j).image Prod.fst ⊆ u := by
    intro i hi; obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi; exact hs j l hl
  refine ⟨linearTimes _ (linearVar _), ?_, ?_⟩
  · simp only [clauseCert, map_mul, genMap_lift, genMap_clause, violation_bad _ _ h, deltaSet]
    exact Finset.prod_sdiff hsub
  · unfold clauseCert
    have hdeg := (totalDegree_rename_le (Sum.inl : Fin n → CertVar n p c) _).trans
      (deltaSet_degree (u \ (cls j).image Prod.fst) a)
    have hcard : (u \ (cls j).image Prod.fst).card ≤ u.card := Finset.card_le_card Finset.sdiff_subset
    exact (totalDegree_mul _ _).trans (by unfold liftActual placeholderVariable; simp; omega)

end AffineSystemMixedBudget

-- Source module: MixedDualVector
noncomputable section
open scoped BigOperators
namespace AffineSystemMixedBudget
open MvPolynomial
variable {n p c k : ℕ}

theorem affine_eval (A : AffineForm n) (a : Fin n → Bool) :
    evalBool A.toPoly a = A.constant + ∑ i, A.coeff i * boolValue (a i) := by
  let e := eval₂Hom (RingHom.id F2) (fun i => boolValue (a i))
  change e (C A.constant + ∑ i, C (A.coeff i) * X i) = _
  simp [e, eval₂Hom_X']

theorem clause_eval_agrees (cls : Fin c → Clause n) (U : Finset (Fin n))
    (hs : ClausesSupportedOn U cls) (a b : Fin n → Bool) (h : ∀ i ∈ U, b i = a i) (j : Fin c) :
    evalBool (violation (cls j)) b = evalBool (violation (cls j)) a := by
  rw [evalBool_prod_clause, evalBool_prod_clause]; apply Finset.prod_congr rfl
  intro l hl; have hv := h l.1 (hs j l hl)
  cases he : l.2 <;> simp [falseLiteral, evalBool, he, hv]

def scalarBit (x : F2) : Bool := decide (x = 1)
@[simp] theorem boolValue_scalarBit (x : F2) : boolValue (scalarBit x) = x := by
  rcases f2cases x with rfl | rfl <;> decide
@[simp] theorem scalarBit_boolValue (b : Bool) : scalarBit (boolValue b) = b := by cases b <;> decide

def rowColumn (rows : Fin k → AffineForm n) (i : Fin n) : Fin k → F2 := fun r => (rows r).coeff i
def rowAt (rows : Fin k → AffineForm n) (a : Fin n → Bool) : Fin k → F2 := fun r => evalBool (rows r).toPoly a

theorem separating_weights (U : Finset (Fin n)) (cls : Fin c → Clause n) (rows : Fin k → AffineForm n)
    (hs : ClausesSupportedOn U cls) (hu : AffineCNFUnsatisfiable rows cls)
    (a : Fin n → Bool) (ha : ∀ j, evalBool (violation (cls j)) a = 0) :
    ∃ w : Fin k → F2, (∑ r, w r * rowAt rows a r) = 1 ∧
       ∀ i ∉ U, (∑ r, w r * (rows r).coeff i) = 0 := by
  classical
  let col (i : Fin n) : Fin k → F2 := if i ∈ U then 0 else rowColumn rows i
  let W := Submodule.span F2 (Set.range col)
  have hout : rowAt rows a ∉ W := by
    intro hv
    obtain ⟨z,hz⟩ := (Submodule.mem_span_range_iff_exists_fun F2).mp hv
    let t (i : Fin n) := if i ∈ U then 0 else z i
    let b (i : Fin n) := scalarBit (boolValue (a i) + t i)
    have heq : ∀ i ∈ U, b i = a i := by intro i hi; simp [b, t, hi]
    apply hu; refine ⟨b, fun r => ?_, fun j => (clause_eval_agrees cls U hs a b heq j).trans (ha j)⟩
    have hcol (i : Fin n) : (z i • col i) r = (rows r).coeff i * t i := by
      by_cases hi : i ∈ U <;> simp [col, t, hi, rowColumn, mul_comm]
    have hr : (∑ i, (rows r).coeff i * t i) = rowAt rows a r := by
      simpa only [Finset.sum_apply, hcol] using congrFun hz r
    calc evalBool (rows r).toPoly b = rowAt rows a r + ∑ i, (rows r).coeff i * t i := by
           simp only [rowAt, affine_eval, b, boolValue_scalarBit, mul_add, Finset.sum_add_distrib, add_assoc]
         _ = 0 := by rw [hr, CharTwo.add_self_eq_zero]
  have hnot : ¬ ∀ φ : Module.Dual F2 (Fin k → F2), φ ∈ W.dualAnnihilator → φ (rowAt rows a) = 0 :=
    fun h => hout ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp h)
  push_neg at hnot
  obtain ⟨φ,hφ,hv⟩ := hnot
  let w (r : Fin k) := φ (Pi.single r 1)
  have dot (v : Fin k → F2) : φ v = ∑ r, w r * v r := by
    have hrep : (∑ r : Fin k, v r • Pi.single r (1 : F2)) = v := by
      ext s; simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    calc φ v = φ (∑ r : Fin k, v r • Pi.single r (1 : F2)) := congrArg φ hrep.symm
         _ = _ := by simp [w, mul_comm]
  refine ⟨w, ?_, ?_⟩
  · rw [← dot]; exact (f2cases _).resolve_left hv
  · intro i hi
    have hmem : col i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hz := (Submodule.mem_dualAnnihilator φ).mp hφ _ hmem
    simpa only [dot, col, if_neg hi, rowColumn] using hz

end AffineSystemMixedBudget

-- Source module: MixedDualRow
noncomputable section
open scoped BigOperators
namespace AffineSystemMixedBudget
open MvPolynomial
variable {n p c k : ℕ}

private theorem distribute_rows {R : Type*} [CommSemiring R] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → R) (M : ι → κ → R) (y : κ → R) :
    (∑ r, w r * ∑ j, M r j * y j) = ∑ j, (∑ r, w r * M r j) * y j := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem dualRow_branch {U : Finset (Fin n)} {raw : Fin p → Poly n} {cls : Fin c → Clause n}
    {rows : Fin k → AffineForm n} {t : Fin k → Fin p → F2}
    (h : UnsatInput U raw cls rows t) (a : Fin n → Bool) (ha : ∀ j, evalBool (violation (cls j)) a = 0) :
    ∃ g : Fin p → F2, ∃ b : Fin n → F2, (∀ i ∉ U, b i = 0) ∧
      (∑ j, C (g j) * raw j) = 1 + ∑ i ∈ U, C (b i) * (X i + C (boolValue (a i))) := by
  classical
  obtain ⟨hs,ht,hu⟩ := h
  obtain ⟨w,hw,hout⟩ := separating_weights U cls rows hs hu a ha
  let g j := ∑ r, w r * t r j
  let b i := ∑ r, w r * (rows r).coeff i
  let c0 := ∑ r, w r * (rows r).constant
  have raw_eq : (∑ j, C (g j) * raw j) = ∑ r, C (w r) * (rows r).toPoly := by
    have ht' (r : Fin k) : (rows r).toPoly = ∑ j, C (t r j) * raw j := ht r
    simp only [ht', g, map_sum, map_mul]
    exact (distribute_rows (fun r => C (w r)) (fun r j => C (t r j)) raw).symm
  have restrictSum {R : Type} [AddCommMonoid R] (f : Fin n → R) (hf : ∀ i ∉ U, f i = 0) :
      (∑ i, f i) = ∑ i ∈ U, f i := by
    symm; exact Finset.sum_subset (Finset.subset_univ U) (fun i _ hi => hf i hi)
  have hval : c0 + ∑ i ∈ U, b i * boolValue (a i) = 1 := by
    simp only [rowAt, affine_eval, mul_add, Finset.sum_add_distrib] at hw
    rw [distribute_rows] at hw
    change c0 + (∑ i, b i * boolValue (a i)) = 1 at hw
    rw [restrictSum (fun i => b i * boolValue (a i)) (fun i hi => by change (∑ r, w r * (rows r).coeff i) * _ = 0; rw [hout i hi, zero_mul])] at hw
    exact hw
  have hpol : (∑ r, C (w r) * (rows r).toPoly : Poly n) = C c0 + ∑ i ∈ U, C (b i) * X i := by
    simp only [AffineForm.toPoly, mul_add, Finset.sum_add_distrib]
    rw [distribute_rows]
    simp only [c0, b, map_sum, map_mul]
    apply congrArg (_ + ·)
    apply restrictSum
    intro i hi
    have hz : (∑ r, C (w r) * C ((rows r).coeff i) : Poly n) = 0 := by
      simpa only [map_sum, map_mul, map_zero] using congrArg (C (σ := Fin n)) (hout i hi)
    rw [hz, zero_mul]
  have hconst : (C c0 : Poly n) + (∑ i ∈ U, C (b i) * C (boolValue (a i))) = 1 := by
    simpa only [map_add, map_sum, map_mul, map_one] using congrArg (C (σ := Fin n)) hval
  refine ⟨g,b,hout,?_⟩
  rw [raw_eq, hpol, ← hconst, show (∑ i ∈ U, C (b i) * (X i + C (boolValue (a i))) : Poly n) =
      (∑ i ∈ U, C (b i) * X i) + ∑ i ∈ U, C (b i) * C (boolValue (a i)) by simp [mul_add, Finset.sum_add_distrib]]
  generalize (∑ i ∈ U, C (b i) * C (boolValue (a i)) : Poly n) = z
  generalize (∑ i ∈ U, C (b i) * X i : Poly n) = y
  calc C c0 + y = (C c0 + y) + (z + z) := by rw [CharTwo.add_self_eq_zero, add_zero]
       _ = _ := by ac_rfl

end AffineSystemMixedBudget

-- Source module: MixedAffineBranch
noncomputable section
open scoped BigOperators
namespace AffineSystemMixedBudget
open MvPolynomial
variable {n p c : ℕ}

def wordProd (a : Fin n → Bool) (l : List (Fin n)) : Poly n := (l.map (matchBit a)).prod
@[simp] theorem wordProd_nil (a : Fin n → Bool) : wordProd a [] = 1 := rfl
@[simp] theorem wordProd_cons (a : Fin n → Bool) (i : Fin n) (l) : wordProd a (i::l) = matchBit a i * wordProd a l := rfl
@[simp] theorem wordProd_finset (a : Fin n → Bool) (s : Finset (Fin n)) : wordProd a s.toList = deltaSet s a := Finset.prod_map_toList _ _

def selectTerm {α : Type} [Zero α] (b : F2) (z : α) : α := if b = 0 then 0 else z

theorem select_linear (b : F2) {z : CertPoly n p c} (h : PlaceholderLinear z) : PlaceholderLinear (selectTerm b z) := by
  unfold selectTerm; split <;> first | exact linearZero | exact h

theorem select_degree (b : F2) {ι : Type} (z : MvPolynomial ι F2) : (selectTerm b z).totalDegree ≤ z.totalDegree := by
  unfold selectTerm; split <;> simp

def wordErr (a : Fin n → Bool) (b : Fin n → F2) : List (Fin n) → CertPoly n p c
  | [] => 0
  | i :: l => liftActual (matchBit a i) * wordErr a b l +
      liftActual (wordProd a l) * selectTerm (b i) (placeholderVariable (.inr (.inr i)))

def rawTerm (g : Fin p → F2) (j : Fin p) : CertPoly n p c := selectTerm (g j) (placeholderVariable (.inl j))
def rawSum (g : Fin p → F2) : CertPoly n p c := ∑ j, rawTerm g j

theorem wordProd_degree (a : Fin n → Bool) (l) : (wordProd a l).totalDegree ≤ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [wordProd_cons, List.length_cons]
    exact (totalDegree_mul _ _).trans (by have h := matchBit_degree a i; omega)

theorem wordErr_linear (a : Fin n → Bool) (b : Fin n → F2) (l) : PlaceholderLinear (wordErr (p:=p) (c:=c) a b l) := by
  induction l with
  | nil => exact linearZero
  | cons i l ih => exact linearPlus (linearTimes _ ih) (linearTimes _ (select_linear _ (linearVar _)))

theorem wordErr_degree (a : Fin n → Bool) (b : Fin n → F2) (l) : (wordErr (p:=p) (c:=c) a b l).totalDegree ≤ l.length := by
  induction l with
  | nil => simp [wordErr]
  | cons i l ih =>
    simp only [wordErr, List.length_cons]
    apply (totalDegree_add _ _).trans; apply max_le
    · apply (totalDegree_mul _ _).trans
      have hd := (totalDegree_rename_le (Sum.inl : Fin n → CertVar n p c) _).trans (matchBit_degree a i)
      unfold liftActual; omega
    · apply (totalDegree_mul _ _).trans
      have hd := (totalDegree_rename_le (Sum.inl : Fin n → CertVar n p c) _).trans (wordProd_degree a l)
      have hb := select_degree (b i) (placeholderVariable (.inr (.inr i)) : CertPoly n p c)
      simp only [placeholderVariable, totalDegree_X] at hb
      unfold liftActual placeholderVariable; omega

theorem gen_wordErr (raw : Fin p → Poly n) (cls : Fin c → Clause n) (a : Fin n → Bool) (b : Fin n → F2) (l) :
    genMap raw cls (wordErr a b l) = wordProd a l *
      (l.map (fun i => C (b i) * (X i + C (boolValue (a i))))).sum := by
  induction l with
  | nil => simp [wordErr]
  | cons i l ih =>
    have hb : genMap raw cls (selectTerm (b i) (placeholderVariable (.inr (.inr i)))) =
        matchBit a i * (C (b i) * (X i + C (boolValue (a i)))) := by
      rcases f2cases (b i) with h | h <;> simp [h, selectTerm, matchBit_mul]
    simp only [wordErr, map_add, map_mul, genMap_lift, ih, hb, List.map_cons, List.sum_cons, wordProd_cons]
    ring

theorem sum_linear {ι : Type} (s : Finset ι) (f : ι → CertPoly n p c) (h : ∀ i ∈ s, PlaceholderLinear (f i)) :
    PlaceholderLinear (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (linearZero (n:=n) (p:=p) (c:=c))
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact linearPlus (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem sum_degree {ι τ : Type} (s : Finset ι) (f : ι → MvPolynomial τ F2) (d : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (totalDegree_add _ _).trans (max_le (h i (by simp)) (ih (fun j hj => h j (by simp [hj]))))

theorem rawSum_linear (g : Fin p → F2) : PlaceholderLinear (rawSum (n:=n) (c:=c) g) :=
  sum_linear _ _ (fun j _ => select_linear _ (linearVar _))

theorem rawSum_degree (g : Fin p → F2) : (rawSum (n:=n) (c:=c) g).totalDegree ≤ 1 := by
  apply sum_degree; intro j _
  exact (select_degree _ _).trans (by simp [placeholderVariable])

theorem gen_rawSum (raw : Fin p → Poly n) (cls : Fin c → Clause n) (g : Fin p → F2) : genMap raw cls (rawSum g) = ∑ j, C (g j) * raw j := by
  unfold rawSum; rw [map_sum]; apply Finset.sum_congr rfl; intro j _
  rcases f2cases (g j) with h | h <;> simp [rawTerm, selectTerm, h]

def affineCert (u : Finset (Fin n)) (a : Fin n → Bool) (b : Fin n → F2) (g : Fin p → F2) : CertPoly n p c :=
  liftActual (deltaSet u a) * rawSum g + wordErr a b u.toList

theorem affineCert_spec (raw : Fin p → Poly n) (cls : Fin c → Clause n) (u : Finset (Fin n))
    (a : Fin n → Bool) (b : Fin n → F2) (g : Fin p → F2)
    (h : (∑ j, C (g j) * raw j) = 1 + ∑ i ∈ u, C (b i) * (X i + C (boolValue (a i)))) :
    PlaceholderLinear (affineCert (c:=c) u a b g) ∧ genMap raw cls (affineCert u a b g) = deltaSet u a ∧
    (affineCert (c:=c) u a b g).totalDegree ≤ u.card + 1 := by
  refine ⟨linearPlus (linearTimes _ (rawSum_linear _)) (wordErr_linear ..), ?_, ?_⟩
  · simp only [affineCert, map_add, map_mul, genMap_lift, gen_rawSum, gen_wordErr, wordProd_finset, Finset.sum_map_toList, h, mul_add, mul_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · apply (totalDegree_add _ _).trans; apply max_le
    · apply (totalDegree_mul _ _).trans
      have hd := (totalDegree_rename_le (Sum.inl : Fin n → CertVar n p c) _).trans (deltaSet_degree u a)
      exact Nat.add_le_add hd (rawSum_degree _)
    · exact (wordErr_degree a b u.toList).trans (by simp)

end AffineSystemMixedBudget

-- Source module: MixedDAGBuilder
noncomputable section

namespace AffineSystemMixedBudget

/-- An explicit finite gate prefix whose pointers are all topologically valid. -/
structure GatePrefix (v : ℕ) where
  gates : List Gate
  earlier : ∀ i (_hi : i < gates.length),
    match gates[i]? with
    | none => False
    | some .zero => True
    | some .one => True
    | some (.add l r) => l < v + i ∧ r < v + i
    | some (.mul l r) => l < v + i ∧ r < v + i

namespace GatePrefix

variable {v : ℕ}

/-- A reference is a physical input-or-gate node number. -/
def HasRef (P : GatePrefix v) (r : ℕ) : Prop := r < v + P.gates.length

/-- Evaluation values, including the original inputs followed by each gate value. -/
def values {α : Type} [Zero α] [One α] [Add α] [Mul α]
    (P : GatePrefix v) (x : Fin v → α) : List α :=
  P.gates.foldl (fun vs g => vs ++ [g.eval vs]) (List.ofFn x)

lemma values_length {α : Type} [Zero α] [One α] [Add α] [Mul α]
    (P : GatePrefix v) (x : Fin v → α) :
    (P.values x).length = v + P.gates.length := by
  have hfold : ∀ (gs : List Gate) (vs : List α),
      (gs.foldl (fun ys g => ys ++ [g.eval ys]) vs).length = vs.length + gs.length := by
    intro gs
    induction gs with
    | nil => intro vs; simp
    | cons g gs ih =>
        intro vs
        simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
  simpa [values, List.length_ofFn] using hfold P.gates (List.ofFn x)

/-- Legal operands for a single appended gate, in the same order as `ArithmeticDAG`. -/
def GateOK (bound : ℕ) : Gate → Prop
  | .add i j | .mul i j => i < bound ∧ j < bound
  | _ => True

def append (P : GatePrefix v) (g : Gate) (hg : GateOK (v + P.gates.length) g) : GatePrefix v :=
  ⟨P.gates ++ [g], by
    intro i hi
    by_cases h : i < P.gates.length
    · rw [List.getElem?_append_left h]; exact P.earlier i h
    · simp only [List.length_append, List.length_singleton] at hi
      have he : i = P.gates.length := by omega
      subst i
      rw [List.getElem?_concat_length]
      cases g <;> exact hg⟩

theorem append_length (P : GatePrefix v) (g : Gate) (hg) :
    (P.append g hg).gates.length = P.gates.length + 1 := by simp [append]

theorem values_append_gate {α : Type} [Zero α] [One α] [Add α] [Mul α]
    (P : GatePrefix v) (x : Fin v → α) (g : Gate) (hg) :
    (P.append g hg).values x = P.values x ++ [g.eval (P.values x)] := by
  simp [values, append, List.foldl_append]

theorem values_input {α : Type} [Zero α] [One α] [Add α] [Mul α]
    (P : GatePrefix v) (x : Fin v → α) (i : Fin v) : (P.values x)[i.val]? = some (x i) := by
  have stable (gs : List Gate) (vs : List α) (h : i.val < vs.length) :
      (gs.foldl (fun ys g => ys ++ [g.eval ys]) vs)[i.val]? = vs[i.val]? := by
    induction gs generalizing vs with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.foldl_cons]
      rw [ih _ (by simpa using Nat.lt_succ_of_lt h), List.getElem?_append_left h]
  unfold values
  rw [stable _ _ (by simpa using i.isLt), List.getElem?_ofFn, dif_pos i.isLt]

end GatePrefix

/-- A completed prefix and any in-range output form an `ArithmeticDAG`. -/
def GatePrefix.toDAG {v : ℕ} (P : GatePrefix v) (out : ℕ) (hout : out < v + P.gates.length) :
    ArithmeticDAG v :=
  ⟨P.gates, out, P.earlier, hout⟩

lemma eval_eq_values {v : ℕ} {α : Type} [Zero α] [One α] [Add α] [Mul α]
    (P : GatePrefix v) (out : ℕ) (hout : out < v + P.gates.length)
    (x : Fin v → α) :
    (P.toDAG out hout).eval x = (P.values x)[out]?.getD 0 := rfl

/-- Starting prefix, also valid when there are no inputs. -/
def emptyPrefix (v : ℕ) : GatePrefix v := ⟨[], by intro i hi; simp at hi⟩

/-- The certificate-variable inputs are partitioned in the same order as `CertVar`. -/
def certVarInputIndex {n p c : ℕ} : CertVar n p c → Fin (n + p + c + n)
  | .inl i => ⟨i.val, by omega⟩
  | .inr (.inl j) => ⟨n + j.val, by omega⟩
  | .inr (.inr (.inl j)) => ⟨n + p + j.val, by omega⟩
  | .inr (.inr (.inr i)) => ⟨n + p + c + i.val, by omega⟩

lemma decodedVariable_certVarInputIndex {n p c : ℕ} (w : CertVar n p c) :
    decodedVariable (certVarInputIndex w) = w := by
  rcases w with i | j | j | i
  · simp [certVarInputIndex, decodedVariable, i.isLt]
  · have h₁ : ¬ n + j.val < n := by omega
    have h₂ : n + j.val < n + p := by omega
    simp [certVarInputIndex, decodedVariable, h₁, h₂]
  · have h₁ : ¬ n + p + j.val < n := by omega
    have h₂ : ¬ n + p + j.val < n + p := by omega
    have h₃ : n + p + j.val < n + p + c := by omega
    simp [certVarInputIndex, decodedVariable, h₁, h₂, h₃, Fin.ext_iff]; omega
  · have h₁ : ¬ n + p + c + i.val < n := by omega
    have h₂ : ¬ n + p + c + i.val < n + p := by omega
    have h₃ : ¬ n + p + c + i.val < n + p + c := by omega
    simp [certVarInputIndex, decodedVariable, h₁, h₂, h₃, Fin.ext_iff]; omega

end AffineSystemMixedBudget

-- Source module: MixedCircuitSteps
noncomputable section
open scoped BigOperators
namespace AffineSystemMixedBudget
namespace CostCircuit
variable {v : ℕ} {α : Type} [Zero α] [One α] [Add α] [Mul α]

def Holds (x : Fin v → α) (P : GatePrefix v) (y : α) : Prop :=
  ∃ i : ℕ, i < v + P.gates.length ∧ (P.values x)[i]?.getD 0 = y

structure Added (x : Fin v → α) (P Q : GatePrefix v) (k : ℕ) : Prop where
  bound : Q.gates.length ≤ P.gates.length + k
  keep : ∀ {z}, Holds x P z → Holds x Q z

def Make (x : Fin v → α) (P : GatePrefix v) (k : ℕ) (post : GatePrefix v → Prop) : Prop :=
  ∃ Q, Added x P Q k ∧ post Q

theorem Added.refl (x : Fin v → α) (P : GatePrefix v) : Added x P P 0 := ⟨by simp, id⟩
theorem Added.trans {x : Fin v → α} {P Q R : GatePrefix v} {a b} (u : Added x P Q a) (v' : Added x Q R b) :
    Added x P R (a+b) := ⟨by have := u.bound; have := v'.bound; omega, fun h => v'.keep (u.keep h)⟩
theorem Added.weaken {x : Fin v → α} {P Q : GatePrefix v} {a b} (h : Added x P Q a) (hb : a ≤ b) :
    Added x P Q b := ⟨by have := h.bound; omega, h.keep⟩
theorem Make.weaken {x : Fin v → α} {P : GatePrefix v} {a b} {post} (h : Make x P a post) (hb : a ≤ b) : Make x P b post := by
  obtain ⟨Q,e,hq⟩ := h; exact ⟨Q,e.weaken hb,hq⟩
theorem Make.bind {x : Fin v → α} {P : GatePrefix v} {a b} {post post'} (h : Make x P a post)
    (g : ∀ Q, Added x P Q a → post Q → Make x Q b post') : Make x P (a+b) post' := by
  obtain ⟨Q,e,hq⟩ := h; obtain ⟨R,f,hr⟩ := g Q e hq; exact ⟨R,e.trans f,hr⟩

theorem available_input (x : Fin v → α) (P : GatePrefix v) (i : Fin v) : Holds x P (x i) :=
  ⟨i, by omega, by rw [P.values_input]; rfl⟩

theorem emit (x : Fin v → α) (P : GatePrefix v) (g : Gate) (hg : GatePrefix.GateOK (v+P.gates.length) g) :
    Make x P 1 (fun Q => Holds x Q (g.eval (P.values x))) := by
  let Q := P.append g hg
  have hlen : Q.gates.length = P.gates.length + 1 := P.append_length _ _
  have hv := P.values_append_gate x g hg
  refine ⟨Q,⟨by omega, ?_⟩, ?_⟩
  · rintro z ⟨i,hi,he⟩; refine ⟨i, by omega, ?_⟩
    change ((P.append g hg).values x)[i]?.getD 0 = z
    rw [hv, List.getElem?_append_left ((P.values_length x).symm ▸ hi)]; exact he
  · refine ⟨(P.values x).length, by rw [P.values_length]; omega, ?_⟩
    change ((P.append g hg).values x)[(P.values x).length]?.getD 0 = _
    rw [hv, List.getElem?_concat_length]; rfl

theorem zeroGate (x : Fin v → α) (P : GatePrefix v) : Make x P 1 (fun Q => Holds x Q 0) := emit x P .zero trivial
theorem oneGate (x : Fin v → α) (P : GatePrefix v) : Make x P 1 (fun Q => Holds x Q 1) := emit x P .one trivial

theorem addGate {x : Fin v → α} {P : GatePrefix v} {y z : α} (hy : Holds x P y) (hz : Holds x P z) :
    Make x P 1 (fun Q => Holds x Q (y + z)) := by
  obtain ⟨i,hi,rfl⟩ := hy; obtain ⟨j,hj,rfl⟩ := hz; exact emit x P (.add i j) ⟨hi,hj⟩
theorem mulGate {x : Fin v → α} {P : GatePrefix v} {y z : α} (hy : Holds x P y) (hz : Holds x P z) :
    Make x P 1 (fun Q => Holds x Q (y * z)) := by
  obtain ⟨i,hi,rfl⟩ := hy; obtain ⟨j,hj,rfl⟩ := hz; exact emit x P (.mul i j) ⟨hi,hj⟩

theorem avar {n p c : ℕ} (P : GatePrefix (n+p+c+n)) (w : CertVar n p c) :
    Holds (decodedInput (n:=n) (p:=p) (c:=c)) P (MvPolynomial.X w) := by
  simpa [decodedInput, decodedVariable_certVarInputIndex] using available_input (decodedInput (n:=n) (p:=p) (c:=c)) P (certVarInputIndex w)

theorem listSum {ι : Type} {R : Type} [Semiring R] {x : Fin v → R} (f : ι → R) (d : ℕ)
    (hf : ∀ i P, Make x P d (fun Q => Holds x Q (f i))) (l : List ι) (P : GatePrefix v) :
    Make x P ((d+1)*l.length+1) (fun Q => Holds x Q (l.map f).sum) := by
  induction l generalizing P with
  | nil => simpa using zeroGate x P
  | cons i l ih =>
    obtain ⟨Q,e,hy⟩ := ih P
    obtain ⟨R',e',hz⟩ := hf i Q
    obtain ⟨T,e'',h⟩ := addGate hz (e'.keep hy)
    refine ⟨T,((e.trans e').trans e'').weaken ?_, ?_⟩
    · simp only [List.length_cons, Nat.mul_succ]; omega
    · simpa using h

theorem realize {x : Fin v → α} {b : ℕ} {z : α}
    (h : Make x (emptyPrefix v) b (fun Q => Holds x Q z)) :
    ∃ D : ArithmeticDAG v, D.eval x = z ∧ dagNodeCount D ≤ v + b := by
  obtain ⟨Q,e,i,hi,hz⟩ := h
  refine ⟨Q.toDAG i hi, hz, ?_⟩
  have hlen : Q.gates.length ≤ b := by simpa [emptyPrefix] using e.bound
  exact Nat.add_le_add_left hlen _

end CostCircuit
end AffineSystemMixedBudget

-- Source module: MixedCompileBranch
noncomputable section
open scoped BigOperators
namespace AffineSystemMixedBudget
open MvPolynomial CostCircuit
variable {n p c : ℕ}

abbrev mixedInput := decodedInput (n:=n) (p:=p) (c:=c)
abbrev Prefix (n p c : ℕ) := GatePrefix (n+p+c+n)

theorem makeMatchBit (a : Fin n → Bool) (i : Fin n) (P : Prefix n p c) :
    Make mixedInput P 2 (fun Q => Holds mixedInput Q (liftActual (matchBit a i))) := by
  have hx : Holds mixedInput P (X (.inl i) : CertPoly n p c) := avar P (.inl i)
  cases h : a i with
  | true => exact ⟨P,(Added.refl _ _).weaken (by decide), by simpa [liftActual, matchBit, h] using hx⟩
  | false =>
    obtain ⟨Q,e,h1⟩ := oneGate mixedInput P
    obtain ⟨R,f,hr⟩ := addGate h1 (e.keep hx)
    exact ⟨R,e.trans f,by simpa [liftActual, matchBit, h] using hr⟩

theorem makeSelect (b : F2) (v : Placeholder p c n) (P : Prefix n p c) :
    Make mixedInput P 1 (fun Q => Holds mixedInput Q (selectTerm b (placeholderVariable v))) := by
  unfold selectTerm; split
  · exact zeroGate _ _
  · exact ⟨P,(Added.refl _ _).weaken (by decide), avar P (.inr v)⟩

theorem makeWordPair (a : Fin n → Bool) (b : Fin n → F2) (l : List (Fin n)) (P : Prefix n p c) :
    Make mixedInput P (7*l.length+2) (fun Q =>
      Holds mixedInput Q (liftActual (wordProd a l)) ∧ Holds mixedInput Q (wordErr (p:=p) (c:=c) a b l)) := by
  induction l generalizing P with
  | nil =>
    obtain ⟨Q,e,hy⟩ := oneGate mixedInput P
    obtain ⟨R,f,hz⟩ := zeroGate mixedInput Q
    exact ⟨R,(e.trans f).weaken (by simp),by simpa [liftActual] using f.keep hy,hz⟩
  | cons i l ih =>
    obtain ⟨Q,e,hp,hq⟩ := ih P
    obtain ⟨R,f,hm⟩ := makeMatchBit a i Q
    obtain ⟨S,g,hp'⟩ := mulGate hm (f.keep hp)
    obtain ⟨T,h,hmq⟩ := mulGate (g.keep hm) (g.keep (f.keep hq))
    obtain ⟨V,k,hb⟩ := makeSelect (b i) (.inr (.inr i)) T
    obtain ⟨W,m,hpb⟩ := mulGate (k.keep (h.keep (g.keep (f.keep hp)))) hb
    obtain ⟨Y,j,hres⟩ := addGate (m.keep (k.keep hmq)) hpb
    refine ⟨Y,((((((e.trans f).trans g).trans h).trans k).trans m).trans j).weaken ?_, ?_, hres⟩
    · simp [Nat.mul_succ]
    · simpa [liftActual] using j.keep (m.keep (k.keep (h.keep hp')))

theorem makeRawSum (g : Fin p → F2) (P : Prefix n p c) :
    Make mixedInput P (2*p+1) (fun Q => Holds mixedInput Q (rawSum g)) := by
  have h := listSum (x:=mixedInput (n:=n) (p:=p) (c:=c)) (rawTerm g) 1 (fun j T => makeSelect (g j) (.inl j) T) (Finset.univ : Finset (Fin p)).toList P
  simpa [Finset.sum_map_toList, rawSum] using h

def branchBudget (u p : ℕ) := 7*u + 2*p + 6

theorem makeAffineCert (u : Finset (Fin n)) (a : Fin n → Bool) (b : Fin n → F2) (g : Fin p → F2) (P : Prefix n p c) :
    Make mixedInput P (branchBudget u.card p) (fun Q => Holds mixedInput Q (affineCert u a b g)) := by
  obtain ⟨Q,e,hp,hq⟩ := makeWordPair a b u.toList P
  rw [wordProd_finset] at hp
  obtain ⟨R,f,hr⟩ := makeRawSum g Q
  obtain ⟨S,j,hs⟩ := mulGate (f.keep hp) hr
  obtain ⟨T,k,ht⟩ := addGate hs (j.keep (f.keep hq))
  exact ⟨T,(((e.trans f).trans j).trans k).weaken (by simp [branchBudget]; omega),ht⟩

theorem makeClauseCert (u : Finset (Fin n)) (a : Fin n → Bool) (cls : Fin c → Clause n) (j : Fin c) (P : Prefix n p c) :
    Make mixedInput P (branchBudget u.card p) (fun Q => Holds mixedInput Q (clauseCert u a cls j)) := by
  let s := u \ (cls j).image Prod.fst
  have hsub : s.card ≤ u.card := Finset.card_le_card Finset.sdiff_subset
  obtain ⟨Q,e,hp,_⟩ := makeWordPair a (fun _ => 0) s.toList P
  rw [wordProd_finset] at hp
  obtain ⟨R,f,hr⟩ := mulGate hp (avar Q (.inr (.inr (.inl j))))
  exact ⟨R,(e.trans f).weaken (by simp [branchBudget]; omega),hr⟩

end AffineSystemMixedBudget

-- Source module: MixedComplete
noncomputable section
open scoped BigOperators
namespace AffineSystemMixedBudget
open MvPolynomial CostCircuit

theorem complete_mixed_budget : MixedBudgetStatement := by
  classical
  refine ⟨10, by decide, ?_⟩
  intro n p c k U raw cls rows t h
  have branch (s : Finset (Fin n)) : ∃ f : CertPoly n p c,
      PlaceholderLinear f ∧ genMap raw cls f = deltaSet U (bitsOf s) ∧ f.totalDegree ≤ U.card+1 ∧
      ∀ P : Prefix n p c, Make mixedInput P (branchBudget U.card p) (fun Q => Holds mixedInput Q f) := by
    by_cases ha : ∀ j, evalBool (violation (cls j)) (bitsOf s) = 0
    · obtain ⟨g,b,_,hb⟩ := dualRow_branch h (bitsOf s) ha
      obtain ⟨hl,he,hd⟩ := affineCert_spec raw cls U (bitsOf s) b g hb
      exact ⟨_,hl,he,hd,makeAffineCert U (bitsOf s) b g⟩
    · push_neg at ha
      obtain ⟨j,hj⟩ := ha
      obtain ⟨hl,he,hd⟩ := clauseCert_spec raw cls U (bitsOf s) j h.1 hj
      exact ⟨_,hl,he,hd,makeClauseCert U (bitsOf s) cls j⟩
  choose f hl he hd hb using branch
  let F : CertPoly n p c := ∑ s ∈ U.powerset, f s
  have hlin : PlaceholderLinear F := sum_linear _ _ (fun s _ => hl s)
  have hgen : genMap raw cls F = 1 := by
    unfold F; simp only [map_sum, he]; exact deltaPartition U
  have hdegree : F.totalDegree ≤ U.card+1 := sum_degree _ _ _ (fun s _ => hd s)
  have hg := listSum f (branchBudget U.card p) hb U.powerset.toList (emptyPrefix (n+p+c+n))
  rw [Finset.sum_map_toList, Finset.length_toList, Finset.card_powerset] at hg
  obtain ⟨D,hD,hsize⟩ := realize hg
  change D.eval mixedInput = F at hD
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · change PlaceholderLinear (D.eval mixedInput); rwa [hD]
  · change setAllPlaceholdersZero (D.eval mixedInput) = 0; rw [hD]; exact linearNull hlin
  · change genMap raw cls (D.eval mixedInput) = 1; rwa [hD]
  · change (D.eval mixedInput).totalDegree ≤ U.card+1; rwa [hD]
  · let T := inputEncodingSize U raw cls rows t + U.card + 1
    have hN : n + p + c ≤ inputEncodingSize U raw cls rows t := by unfold inputEncodingSize; omega
    have h1 : n+p+c+n+1 ≤ 2*T := by dsimp [T]; omega
    have h2 : branchBudget U.card p + 1 ≤ 8*T := by dsimp [T, branchBudget]; omega
    have hpos : 0 < 2^U.card := pow_pos (by decide : 0 < (2:ℕ)) _
    have h3 := h1.trans (Nat.le_mul_of_pos_right (2*T) hpos)
    have h4 := Nat.mul_le_mul_right (2^U.card) h2
    apply hsize.trans
    calc n+p+c+n+((branchBudget U.card p + 1)*2^U.card + 1) ≤ (2*T)*2^U.card + (8*T)*2^U.card := by omega
         _ = 10*2^U.card*T := by ring

end AffineSystemMixedBudget

theorem solution : AffineSystemMixedBudget.MixedBudgetStatement := AffineSystemMixedBudget.complete_mixed_budget

#print axioms solution
