-- Prove2me | solution 1 for RSGPaper.QuarticNumericCompile.kernel_poly
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T17:57:20.613787+00:00
-- url     : https://prove2.me/submissions/fbedee67-d3d8-4d10-a4c3-6b4258d6921e

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_97.hex_54.Thm_RSGPaper_QuarticNumericCompile_steps_poly
import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Map

section

set_option autoImplicit false

namespace RSGPaper.EIGLinearSolve

theorem addRows_length (a b : Word) : (addRows a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [addRows]
  | cons x a ih =>
    cases b with
    | nil => simp [addRows]
    | cons y b => simp [addRows, ih, Nat.succ_max_succ]

theorem eliminate_length (rows : List Row) : (eliminate rows).length = rows.length := by
  unfold eliminate
  cases rows.find? first <;> simp

end RSGPaper.EIGLinearSolve

end

section

set_option autoImplicit false

namespace RSGPaper.EIGLinearRuntime

open EIGLinearSolve
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open RSGPaper.VIGSATParser (list_all_poly)
open QMCNumericRuntime
open Polynomial

@[fun_prop] theorem xor_poly : Poly (fun x : Bool × Bool => (x.1 ^^ x.2)) := by
  have program : Poly (fun x : Bool × Bool => (x.1 || x.2) && !(x.1 && x.2)) := by fun_prop
  exact ⟨program.program.congr _ (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)⟩

@[fun_prop] theorem xor_comp {C : Type} [Coding C] {a b : C → Bool} (ha : Poly a) (hb : Poly b) :
    Poly (fun c => a c ^^ b c) := xor_poly.comp (ha.pair hb)

def addFast (x : Word × Word) : Word :=
  (x.1.zip x.2).map (fun p => p.1 ^^ p.2) ++ (x.1.drop x.2.length ++ x.2.drop x.1.length)

theorem addFast_correct (a b : Word) : addFast (a, b) = addRows a b := by
  induction a generalizing b with
  | nil => simp [addFast, addRows]
  | cons x a ih =>
    cases b with
    | nil => simp [addFast, addRows]
    | cons y b =>
      have h := ih b
      simp [addFast, addRows, ← h]

@[fun_prop] theorem addRows_poly : Poly (fun x : Word × Word => addRows x.1 x.2) := by
  have zipped : Poly (fun x : Word × Word => x.1.zip x.2) := Poly.list_zip
  have both : Poly (fun x : Word × Word => (x.1.zip x.2).map (fun p => p.1 ^^ p.2)) :=
    Poly.list_map (f := fun _ (p : Bool × Bool) => p.1 ^^ p.2) (xor_poly.comp Poly.snd) zipped
  have left : Poly (fun x : Word × Word => x.1.drop x.2.length) :=
    parser_drop_poly.comp (Poly.fst.pair (Poly.list_length.comp Poly.snd))
  have right : Poly (fun x : Word × Word => x.2.drop x.1.length) :=
    parser_drop_poly.comp (Poly.snd.pair (Poly.list_length.comp Poly.fst))
  have fast : Poly addFast := Poly.list_append.comp (both.pair (Poly.list_append.comp (left.pair right)))
  exact ⟨fast.program.congr _ (fun ⟨a, b⟩ => addFast_correct a b)⟩

@[fun_prop] theorem first_poly : Poly first := by unfold first; fun_prop

@[fun_prop] theorem dropFirst_poly : Poly dropFirst := by unfold dropFirst; fun_prop

@[fun_prop] theorem eliminateWith_poly : Poly (fun x : Row × Row => eliminateWith x.1 x.2) := by
  unfold eliminateWith
  fun_prop

def selection (rows : List Row) : Row := rows[rows.findIdx first]?.getD ([], false)

theorem selection_eq (rows : List Row) : selection rows = (rows.find? first).getD ([], false) := by
  rw [selection, List.find?_eq_getElem?_findIdx]

def eliminateFast (rows : List Row) : List Row := rows.map (eliminateWith (selection rows))

theorem eliminateFast_correct (rows : List Row) : eliminateFast rows = eliminate rows := by
  unfold eliminateFast eliminate
  rw [selection_eq]
  cases h : rows.find? first with
  | some found => rfl
  | none =>
    apply List.map_congr_left
    intro r seen
    have notFirst := (List.find?_eq_none.mp h) r seen
    simp [eliminateWith, notFirst]

@[fun_prop] theorem selection_poly : Poly selection := by
  unfold selection
  have find : Poly (fun rows : List Row => rows.findIdx first) := Poly.list_findIdx
    (f := fun (_ : List Row) r => first r) (first_poly.comp Poly.snd) Poly.identity
  exact Poly.list_getD_comp ([], false) Poly.identity find

@[fun_prop] theorem eliminate_poly : Poly eliminate := by
  have fast : Poly eliminateFast := by unfold eliminateFast; fun_prop
  exact ⟨fast.program.congr _ eliminateFast_correct⟩

private theorem tail_le (s : Word) : s.tail.length ≤ s.length := by cases s <;> simp

theorem eliminate_width (rows : List Row) (m : ℕ) (bounded : ∀ r ∈ rows, r.1.length ≤ m) :
    ∀ r ∈ eliminate rows, r.1.length ≤ m := by
  unfold eliminate
  cases h : rows.find? first with
  | none =>
    intro r member
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp member
    exact (tail_le x.1).trans (bounded x inside)
  | some pivot =>
    intro r member
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp member
    have pivotWidth := bounded pivot (List.mem_of_find?_eq_some h)
    unfold eliminateWith
    split
    · change (addRows x.1.tail pivot.1.tail).length ≤ m
      rw [addRows_length, max_le_iff]
      exact ⟨(tail_le _).trans (bounded x inside), (tail_le _).trans pivotWidth⟩
    · exact (tail_le x.1).trans (bounded x inside)

def step (s : List Row × Bool) : List Row := eliminate s.1

@[fun_prop] theorem step_poly : Poly step := eliminate_poly.comp Poly.fst

theorem fold_count (fuel : Word) (rows : List Row) :
    (fuel.foldl (fun s b => step (s, b)) rows).length = rows.length := by
  induction fuel generalizing rows with
  | nil => rfl
  | cons b fuel ih => rw [List.foldl_cons, ih, step, eliminate_length]

theorem fold_width (fuel : Word) (rows : List Row) (m : ℕ) (bounded : ∀ r ∈ rows, r.1.length ≤ m) :
    ∀ r ∈ fuel.foldl (fun s b => step (s, b)) rows, r.1.length ≤ m := by
  induction fuel generalizing rows with
  | nil => exact bounded
  | cons b fuel ih => exact ih (eliminate rows) (eliminate_width rows m bounded)

theorem row_encoding_length (r : Row) : (enc r).length = 6 * r.1.length + 2 := by
  change (encodePair (encodeList encodeBool) encodeBool r).length = _
  simp only [encodePair_length, booleanList_encoding_length]
  have one : ∀ b : Bool, (encodeBool b).length = 1 := by decide
  rw [one]
  omega

theorem rows_encoding_bound (rows : List Row) (m : ℕ) (bounded : ∀ r ∈ rows, r.1.length ≤ m) :
    (enc rows).length ≤ rows.length * (12 * m + 5) := by
  induction rows with
  | nil => simp [show (enc ([] : List Row)) = [] from rfl]
  | cons r rows ih =>
    change (encodeList enc (r :: rows)).length ≤ _
    rw [EncodedList.cons_length, row_encoding_length, List.length_cons, Nat.add_mul, one_mul]
    have head := bounded r List.mem_cons_self
    have tail := ih (fun x hx => bounded x (List.mem_cons_of_mem _ hx))
    change (encodeList enc rows).length ≤ _ at tail
    omega

theorem row_width_le (rows : List Row) (r : Row) (inside : r ∈ rows) : r.1.length ≤ (enc rows).length := by
  induction rows with
  | nil => cases inside
  | cons x xs ih =>
    change r.1.length ≤ (encodeList enc (x :: xs)).length
    rw [EncodedList.cons_length, row_encoding_length]
    rcases List.mem_cons.mp inside with rfl | member
    · omega
    · have remaining := ih member
      change _ ≤ (encodeList enc xs).length at remaining
      omega

private noncomputable def foldBound : Polynomial ℕ := X * (12 * X + 5)

theorem bounded_fold (fuel : Word) (rows : List Row) (pre suf : Word) (_ : fuel = pre ++ suf) :
    (enc (pre.foldl (fun s b => step (s, b)) rows)).length ≤ foldBound.eval (encodePair (encodeList encodeBool) enc (fuel, rows)).length := by
  let n := (encodePair (encodeList encodeBool) enc (fuel, rows)).length
  have nRows : (enc rows).length ≤ n := by
    simp only [n, encodePair_length]
    omega
  have allWidths (r : Row) (inside : r ∈ rows) := (row_width_le rows r inside).trans nRows
  have iter := rows_encoding_bound _ n (fold_width pre rows n allWidths)
  rw [fold_count] at iter
  have cnt : rows.length ≤ n := (EncodedList.length_le enc rows).trans nRows
  change _ ≤ foldBound.eval n
  simp only [foldBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X]
  exact iter.trans (Nat.mul_le_mul_right _ cnt)

@[fun_prop] theorem iterate_poly : Poly (fun x : Word × List Row => x.1.foldl (fun s b => step (s, b)) x.2) :=
  ⟨step_poly.program.listFold false foldBound bounded_fold⟩

theorem run_fold (fuel : Word) (rows : List Row) :
    run fuel.length rows = (fuel.foldl (fun s b => step (s, b)) rows).all (fun r => !r.2) := by
  induction fuel generalizing rows with
  | nil => rfl
  | cons b fuel ih => exact ih (eliminate rows)

@[fun_prop] theorem run_poly : Poly (fun x : Word × List Row => run x.1.length x.2) := by
  have test : Poly (fun x : (Word × List Row) × Row => !x.2.2) := by fun_prop
  have proc := list_all_poly (p := fun (_ : Word × List Row) r => !r.2) test iterate_poly
  exact ⟨proc.program.congr _ (fun ⟨fuel, rows⟩ => (run_fold fuel rows).symm)⟩

end RSGPaper.EIGLinearRuntime

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime
open RSGPaper.VIGSATParser (bits_poly)

@[fun_prop] theorem div_poly : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩

@[fun_prop] theorem mod_poly : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩

@[fun_prop] theorem div_comp {A : Type} [Coding A] {a b : A → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x / b x) := div_poly.comp (ha.pair hb)

@[fun_prop] theorem mod_comp {A : Type} [Coding A] {a b : A → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x % b x) := mod_poly.comp (ha.pair hb)

@[fun_prop] theorem bits_value_poly : Poly Word.value := ⟨BooleanLists.valueProgram⟩

@[fun_prop] theorem powerOfTwo_poly : Poly powerOfTwo := by
  have zeros : Poly (fun xs : List Bool => xs.map (fun _ => false)) :=
    Poly.list_map (f := fun _ _ => false) (OAI.MetricKMedian.Binary.Automatic.Poly.const false) Poly.identity
  exact bits_value_poly.comp (Poly.list_append.comp (zeros.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const [true])))

@[fun_prop] theorem boundedRange_poly : Poly (fun x : List Bool × ℕ => boundedRange x.1 x.2) :=
  parser_take_poly.comp ((Poly.list_indices.comp Poly.fst).pair Poly.snd)

end RSGPaper.EIGNumericRuntime

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericBits

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open EIGNumericRuntime
open EIGBinaryAddress
open EIGSiteChecks

theorem testBit_value (xs : List Bool) (i : ℕ) : (Word.value xs).testBit i = xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => simp
  | cons b xs ih =>
    cases i with
    | zero =>
      rw [Word.value_cons, Nat.testBit_zero]
      cases b <;> simp
    | succ i =>
      rw [Word.value_cons, Nat.testBit_succ]
      have divided : (b.toNat + 2 * Word.value xs) / 2 = Word.value xs := by
        have bound := toNat_le_one b
        omega
      rw [divided, ih i]
      rfl

theorem testBit_bits (n i : ℕ) : n.testBit i = n.bits[i]?.getD false := by
  simpa only [Word.value_bits] using testBit_value n.bits i

@[fun_prop] theorem testBit_poly : Poly (fun x : ℕ × ℕ => x.1.testBit x.2) := by
  let p := Poly.list_getD_comp false (RSGPaper.VIGSATParser.bits_poly.comp Poly.fst) Poly.snd
  exact ⟨p.program.congr _ (fun x => (testBit_bits x.1 x.2).symm)⟩

@[fun_prop] theorem testBit_comp {C : Type} [Coding C] {a b : C → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun c => (a c).testBit (b c)) := testBit_poly.comp (ha.pair hb)

theorem getAddRows (xs ys : List Bool) (i : ℕ) :
    (EIGLinearSolve.addRows xs ys)[i]?.getD false = (xs[i]?.getD false ^^ ys[i]?.getD false) := by
  induction xs generalizing ys i with
  | nil => simp [EIGLinearSolve.addRows]
  | cons x xs ih =>
    cases ys with
    | nil => simp [EIGLinearSolve.addRows]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact ih ys i

theorem xor_value (a b : ℕ) : Word.value (EIGLinearSolve.addRows a.bits b.bits) = (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_value, getAddRows, Nat.testBit_xor, ← testBit_bits, ← testBit_bits]

@[fun_prop] theorem xorNat_poly : Poly (fun x : ℕ × ℕ => (x.1 ^^^ x.2)) := by
  have bits := RSGPaper.VIGSATParser.bits_poly
  have compute := bits_value_poly.comp (EIGLinearRuntime.addRows_poly.comp ((bits.comp Poly.fst).pair (bits.comp Poly.snd)))
  exact ⟨compute.program.congr _ (fun x => xor_value x.1 x.2)⟩

@[fun_prop] theorem xorNat_comp {C : Type} [Coding C] {a b : C → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x ^^^ b x) := xorNat_poly.comp (ha.pair hb)

end RSGPaper.EIGNumericBits

end

section

set_option autoImplicit false

namespace RSGPaper.EIGRawCoefficients

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open EIGBinaryAddress
open EIGNumericRuntime
open EIGNumericBits
open EIGSiteChecks

open VIGSATParser (Clauses list_all_poly)
open scoped BigOperators

@[fun_prop] theorem xorSum_poly : Poly xorSum := by
  let fold := EIGLinearRuntime.xor_poly.program.listFoldLinear false 0 (by
    intro b a
    change (encodeBool (b ^^ a)).length ≤ (encodeBool b).length
    cases a <;> cases b <;> decide)
  let initial := (PolyProgram.identity (encodeList encodeBool)).fanout
    (PolyProgram.constant (encodeList encodeBool) encodeBool false)
  exact ⟨initial.comp fold⟩

end RSGPaper.EIGRawCoefficients

end

section

set_option autoImplicit false

namespace RSGPaper.AffineSolver

open EIGAmbientLabel
open EIGLinearSystem
open EIGSiteChecks (toBool)
open OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem unit_poly : Poly (fun x : Word × ℕ => unit x.1 x.2) := by
  unfold unit
  have compare : Poly (fun x : (Word × ℕ) × ℕ => decide (x.2 = x.1.2)) :=
    Poly.nat_eq_comp Poly.snd (Poly.snd.comp Poly.fst)
  exact Poly.list_map (f := fun x j => decide (j = x.2)) compare (Poly.list_indices.comp Poly.fst)

end RSGPaper.AffineSolver

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticCompilerSizes

open RSGRecognition
open EIGNumericRuntime
open QuarticSATWidth
open QuarticPaddingPipeline
open QuarticChannelLayout
open QuarticGraphSize
open QuarticCanonicalProfiles
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem cap_poly : Poly (fun x : Word × ℕ => cap x.1 x.2) :=
  powerOfTwo_poly.comp parser_take_poly

@[fun_prop] theorem cap_comp {A : Type} [Coding A] {fuel : A → Word} {n : A → ℕ}
    (hf : Poly fuel) (hn : Poly n) : Poly (fun x => cap (fuel x) (n x)) := cap_poly.comp (hf.pair hn)

@[fun_prop] theorem labelWidthRaw_poly : Poly labelWidthRaw := by
  unfold labelWidthRaw blocks coloredExponent dataWidth
  fun_prop

@[fun_prop] theorem posWidthRaw_poly : Poly posWidthRaw := by
  change Poly (fun side => posWidth side)
  simp only [posWidth,positionWidth,firstWidth,nativeWidth,fieldWidth,dataWidth]
  fun_prop

@[fun_prop] theorem labWidthRaw_poly : Poly labWidthRaw := by
  change Poly (fun side => labWidth side)
  simp only [labWidth,labelWidth,positionWidth,firstWidth,nativeWidth,fieldWidth,dataWidth]
  fun_prop

@[fun_prop] theorem tableFuel_poly : Poly (fun x : Word × ℕ => tableFuel x.1 x.2) := by
  unfold tableFuel
  have d := posWidthRaw_poly.comp (Poly.snd : Poly (Prod.snd : Word × ℕ → ℕ))
  have r := labWidthRaw_poly.comp (Poly.snd : Poly (Prod.snd : Word × ℕ → ℕ))
  have e := cap_comp (Poly.fst : Poly (Prod.fst : Word × ℕ → Word)) d
  have n : Poly (fun x : Word × ℕ => 14*(cap x.1 (posWidthRaw x.2)*labWidthRaw x.2)+4) := by
    fun_prop
  exact parser_take_poly.comp (Poly.fst.pair n)

end RSGPaper.QuarticCompilerSizes

end

section

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace RSGPaper.QuarticKernelRuntime

open EIGLinearSolve
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem pinnedRow_poly : Poly (fun x : Word × (ℕ × Bool) => pinnedRow x.1 x.2) := by
  unfold pinnedRow
  fun_prop

@[fun_prop] theorem query_poly : Poly query := by
  have pins : Poly (fun s : State => s.2.map (pinnedRow s.1.1)) :=
    Poly.list_map (f := fun (s : State) (p : ℕ × Bool) => pinnedRow s.1.1 p)
      (pinnedRow_poly.comp (g := fun z : State × (ℕ × Bool) => (z.1.1.1,z.2)) (by fun_prop)) Poly.snd
  have allRows : Poly (fun s : State => s.1.2++s.2.map (pinnedRow s.1.1)) :=
    Poly.list_append.comp ((Poly.snd.comp Poly.fst).pair pins)
  exact EIGLinearRuntime.run_poly.comp ((Poly.fst.comp Poly.fst).pair allRows)

@[fun_prop] theorem step_poly : Poly step := by
  unfold step
  fun_prop

private theorem step_length (s : State) (i : ℕ) :
    (enc (step (s,i))).length ≤ (enc s).length+5*(2*(enc i).length+1) := by
  let b := !query (s.1,(i,false)::s.2)
  let fixedEncoder := encodeList (enc : (ℕ × Bool) → Word)
  change (encodePair (enc : Input → Word) fixedEncoder (s.1,(i,b)::s.2)).length ≤
    (encodePair (enc : Input → Word) fixedEncoder s).length+5*(2*i.bits.length+1)
  have encoded : (enc (i,b)).length = 2*i.bits.length+2 := by
    change (encodePair Nat.bits encodeBool (i,b)).length = _
    rw [encodePair_length]
    have size : ∀ b : Bool, (encodeBool b).length = 1 := by decide
    simp only [size]
  simp only [encodePair_length,fixedEncoder,EncodedList.cons_length,encoded]
  omega

@[fun_prop] theorem finish_poly : Poly finish := by
  have fold : Poly (fun x : List ℕ × State => x.1.foldl (fun a i => step (a,i)) x.2) :=
    ⟨step_poly.program.listFoldLinear 0 5 step_length⟩
  have steps : Poly (fun s : State => List.range s.1.1.length) :=
    Poly.list_indices.comp (Poly.fst.comp Poly.fst)
  exact Poly.snd.comp (fold.comp (steps.pair Poly.identity))

@[fun_prop] theorem read_poly : Poly (fun x : Fixed × ℕ => read x.1 x.2) := by
  have test : Poly (fun x : (Fixed × ℕ) × (ℕ × Bool) => decide (x.2.1 = x.1.2)) := by fun_prop
  have find := Poly.list_findIdx (f := fun (x : Fixed × ℕ) (p : ℕ × Bool) => decide (p.1 = x.2)) test Poly.fst
  exact Poly.snd.comp (Poly.list_getD_comp (0,false) Poly.fst find)

@[fun_prop] theorem pivotPins_poly : Poly (fun x : Word × ℕ => pivotPins x.1 x.2) := by
  have test : Poly (fun x : (Word × ℕ) × ℕ => decide (x.2 < x.1.2)) := by fun_prop
  have small := Poly.list_filter (f := fun x j => decide (j < x.2)) test (Poly.list_indices.comp Poly.fst)
  have pins := Poly.list_map (f := fun (_ : Word × ℕ) j => (j,false)) (by fun_prop) small
  have first : Poly (fun s : Word × ℕ => (s.2,true)) := by fun_prop
  exact Poly.list_cons.comp (first.pair pins)

@[fun_prop] theorem start_poly : Poly (fun x : Input × ℕ => start x.1 x.2) := by
  unfold start
  fun_prop

@[fun_prop] theorem candidate_poly : Poly (fun x : Input × ℕ => candidate x.1 x.2) := by
  have steps : Poly (fun x : Input × ℕ => List.range x.1.1.length) :=
    Poly.list_indices.comp (Poly.fst.comp Poly.fst)
  have term : Poly (fun s : (Input × ℕ) × ℕ => read (finish (start s.1.1 s.1.2)) s.2) :=
    read_poly.comp (((finish_poly.comp start_poly).comp Poly.fst).pair Poly.snd)
  exact Poly.list_map (f := fun x j => read (finish (start x.1 x.2)) j) term steps

theorem generators_poly : Poly generators := by
  have active := Poly.list_filter (f := fun x i => query (start x i)) (query_poly.comp start_poly)
    (Poly.list_indices.comp Poly.fst)
  exact Poly.list_map (f := candidate) candidate_poly active

end RSGPaper.QuarticKernelRuntime

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticNumericLayout

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticCompilerSizes
open QuarticChannelLayout
open BooleanMonomials
open ChartNumericInput
open OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem slice_poly : Poly (fun x : Word × ℕ × ℕ × ℕ =>
    slice x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold slice
  fun_prop

@[fun_prop] theorem slice_comp {A : Type} [Coding A] {fuel : A → Word} {first width code : A → ℕ}
    (hF : Poly fuel) (hI : Poly first) (hW : Poly width) (hC : Poly code) :
    Poly (fun x => slice (fuel x) (first x) (width x) (code x)) :=
  slice_poly.comp (hF.pair (hI.pair (hW.pair hC)))

end RSGPaper.QuarticNumericLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticNumericProfile

open RSGRecognition
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticProfileMatrix
open QuarticGraphSteps
open QuarticEffectiveChart
open QuarticFiniteIndex
open ChartNumericInput
open OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem factorWidth_poly : Poly (fun x : ℕ × ℕ => factorWidth x.1 x.2) := by
  unfold factorWidth
  fun_prop

@[fun_prop] theorem factorStart_poly : Poly (fun x : ℕ × ℕ => factorStart x.1 x.2) := by
  unfold factorStart
  fun_prop

@[fun_prop] theorem factorValue_poly : Poly (fun x : Word × ℕ × ℕ × ℕ =>
    factorValue x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold factorValue
  have args : Poly (fun x : Word × ℕ × ℕ × ℕ => (x.2.1,x.2.2.1)) := by fun_prop
  exact slice_comp Poly.fst (factorStart_poly.comp args) (factorWidth_poly.comp args) (by fun_prop)

@[fun_prop] theorem tableAddress_poly :
    Poly (fun x : Word × ℕ × ℕ × ℕ × ℕ × ℕ =>
      tableAddress x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  unfold tableAddress
  fun_prop

end RSGPaper.QuarticNumericProfile

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericPalette

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open EIGRawCoefficients
open QuarticCompilerSizes
open QuarticNumericLayout
open QuarticNumericProfile
open OAI.MetricKMedian.Binary.Automatic
open VIGSATParser (list_all_poly boolEq_poly)
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem posDim_poly : Poly posDim := by unfold posDim; fun_prop

@[fun_prop] theorem labDim_poly : Poly labDim := by unfold labDim; fun_prop

@[fun_prop] theorem labelFuel_poly : Poly labelFuel :=
  parser_take_poly.comp (Poly.fst.pair labDim_poly)

end RSGPaper.QuarticNumericPalette

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticNumericKernel

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open EIGRawCoefficients
open QuarticCompilerSizes
open QuarticNumericProfile
open QuarticNumericPalette
open OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem factorFor_poly : Poly (fun x : ℕ × ℕ => factorFor x.1 x.2) := by
  unfold factorFor
  fun_prop

@[fun_prop] theorem coordinateFor_poly : Poly (fun x : ℕ × ℕ => coordinateFor x.1 x.2) := by
  unfold coordinateFor
  fun_prop

@[fun_prop] theorem matrixAddress_poly : Poly (fun x : Base × ℕ × ℕ => matrixAddress x.1 x.2.1 x.2.2) := by
  unfold matrixAddress
  let A := Base × ℕ × ℕ
  have d : Poly (fun x : A => x.1.2.1) := Poly.fst.comp (Poly.snd.comp Poly.fst)
  have r : Poly (fun x : A => x.1.2.2) := Poly.snd.comp (Poly.snd.comp Poly.fst)
  have f : Poly (fun x : A => x.1.1) := Poly.fst.comp Poly.fst
  have j : Poly (fun x : A => x.2.2) := Poly.snd.comp Poly.snd
  have k := factorFor_poly.comp (r.pair j)
  have c := coordinateFor_poly.comp (r.pair j)
  have p := factorValue_poly.comp (f.pair (d.pair (k.pair (Poly.fst.comp Poly.snd))))
  exact tableAddress_poly.comp (f.pair (d.pair (r.pair (k.pair (p.pair c)))))

abbrev Coefficient := Base × ℕ × ℕ × ℕ × ℕ × ℕ

@[fun_prop] theorem contribution_poly : Poly (fun x : Coefficient =>
    contribution x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  unfold contribution
  let A := Coefficient
  have first : Poly (fun x : A => matrixAddress x.1 x.2.1 x.2.2.2.2.2) :=
    matrixAddress_poly.comp (g := fun x : A => (x.1,x.2.1,x.2.2.2.2.2)) (by (try dsimp [A]); fun_prop)
  have last : Poly (fun x : A => matrixAddress x.1 (x.2.1 ^^^ x.2.2.1) x.2.2.2.2.2) :=
    matrixAddress_poly.comp (g := fun x : A => (x.1,x.2.1 ^^^ x.2.2.1,x.2.2.2.2.2)) (by (try dsimp [A]); fun_prop)
  have address : Poly (fun x : A => x.2.2.2.2.1) := by (try dsimp [A]); fun_prop
  have equalities := EIGLinearRuntime.xor_poly.comp ((Poly.nat_eq_comp first address).pair (Poly.nat_eq_comp last address))
  exact Poly.bool_and.comp ((show Poly (fun x : A => x.2.2.2.1.testBit x.2.2.2.2.2) from by (try dsimp [A]); fun_prop).pair equalities)

abbrev Query := Base × ℕ × ℕ × ℕ × ℕ

@[fun_prop] theorem entry_poly : Poly (fun x : Query => entry x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold entry
  have test : Poly (fun x : Query × ℕ => contribution x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2) :=
    contribution_poly.comp (g := fun x : Query × ℕ =>
      (x.1.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2.1,x.1.2.2.2.2,x.2)) (by fun_prop)
  exact xorSum_poly.comp (Poly.list_map (f := fun (x : Query) j =>
    contribution x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 j)
    test (Poly.list_indices.comp (labelFuel_poly.comp Poly.fst)))

abbrev RowInput := Base × Word × ℕ × ℕ × ℕ

@[fun_prop] theorem row_poly : Poly (fun x : RowInput => row x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold row
  have test : Poly (fun x : RowInput × ℕ => entry x.1.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2) :=
    entry_poly.comp (g := fun x : RowInput × ℕ => (x.1.1,x.1.2.2.1,x.1.2.2.2.1,x.1.2.2.2.2,x.2)) (by fun_prop)
  have bits := Poly.list_map (f := fun (x : RowInput) a => entry x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 a)
    test (Poly.list_indices.comp (Poly.fst.comp Poly.snd))
  exact bits.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const false)

@[fun_prop] theorem positions_poly : Poly positions := by
  unfold positions
  exact boundedRange_poly.comp (Poly.fst.pair (cap_comp Poly.fst posDim_poly))

@[fun_prop] theorem matrix_poly : Poly (fun x : MatrixInput => matrix x.1 x.2.1 x.2.2) := by
  unfold matrix
  let A := (MatrixInput × Step) × ℕ
  have term : Poly (fun x : A × ℕ => row x.1.1.1.1 x.1.1.1.2.1 x.1.2 x.1.1.2.1 x.2) :=
    row_poly.comp (g := fun x : A × ℕ => (x.1.1.1.1,x.1.1.1.2.1,x.1.2,x.1.1.2.1,x.2)) (by (try dsimp [A]); fun_prop)
  have one := Poly.list_map (f := fun (x : A) c => row x.1.1.1 x.1.1.2.1 x.2 x.1.2.1 c)
    term (Poly.snd.comp (Poly.snd.comp Poly.fst))
  have many := Poly.list_flatMap (f := fun (x : MatrixInput × Step) p => x.2.2.map (row x.1.1 x.1.2.1 p x.2.1))
    one (positions_poly.comp (Poly.fst.comp Poly.fst))
  exact Poly.list_flatMap (f := fun (x : MatrixInput) (s : Step) =>
    (positions x.1).flatMap fun p => s.2.map (row x.1 x.2.1 p s.1))
    many (Poly.snd.comp Poly.snd)

@[fun_prop] theorem generators_poly : Poly generators := by
  unfold generators
  exact QuarticKernelRuntime.generators_poly.comp ((Poly.fst.comp Poly.snd).pair matrix_poly)

end RSGPaper.QuarticNumericKernel

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericGenerators

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticNumericChart
open QuarticNumericKernel
open QuarticCompilerSizes
open OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem base_poly : Poly base := by unfold base; fun_prop

end RSGPaper.QuarticNumericGenerators

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticNumericCompile

open RSGRecognition
open QuarticPaddingMachine
open QuarticCompilerSizes
open OAI.MetricKMedian.Binary.Automatic

attribute [local irreducible] QuarticNumericSteps.steps QuarticNumericDirections.config QuarticNumericModel.prepared
attribute [local irreducible] QuarticNumericGenerators.emission QuarticNumericKernel.generators
attribute [local irreducible] QuarticNumericEmit.encode QuarticNumericPalette.keys

@[fun_prop] theorem parsed_poly : Poly parsed := VIGSATParser.parse_poly.comp Poly.fst

attribute [local irreducible] parsed

@[fun_prop] theorem side_poly : Poly side := QuarticPaddingInput.chosen_poly.comp parsed_poly

attribute [local irreducible] side

@[fun_prop] theorem shape_poly : Poly shape :=
  Poly.snd.pair ((posWidthRaw_poly.comp side_poly).pair
    ((labWidthRaw_poly.comp side_poly).pair (labelWidthRaw_poly.comp side_poly)))

attribute [local irreducible] plan

attribute [local irreducible] shape

@[fun_prop] theorem base_poly : Poly base := QuarticNumericGenerators.base_poly.comp shape_poly

@[fun_prop] theorem kernel_poly_proved : Poly kernel :=
  QuarticNumericKernel.generators_poly.comp
    (base_poly.pair ((tableFuel_poly.comp (Poly.snd.pair side_poly)).pair steps_poly))

attribute [local irreducible] steps labels base

attribute [local irreducible] coloring kernel

end RSGPaper.QuarticNumericCompile

end

theorem solution :
OAI.MetricKMedian.Binary.Automatic.Poly RSGPaper.QuarticNumericCompile.kernel := by
  exact RSGPaper.QuarticNumericCompile.kernel_poly_proved
#print axioms solution
