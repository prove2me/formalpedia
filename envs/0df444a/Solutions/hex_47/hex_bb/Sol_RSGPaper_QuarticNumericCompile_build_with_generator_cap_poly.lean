-- Prove2me | solution 1 for RSGPaper.QuarticNumericCompile.build_with_generator_cap_poly
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T21:10:20.982157+00:00
-- url     : https://prove2.me/submissions/6aaeeca1-8e1e-4b22-9d2a-48e0dbf4b989

import Definitions.hex_59.hex_25.Def_rsg_quartic_generator_cap
import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_5a.hex_63.Thm_RSGPaper_QuarticNumericCompile_coloring_poly
import Theorems.hex_79.hex_c9.Thm_RSGPaper_QuarticNumericCompile_kernel_poly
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
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Nat.Size
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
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
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Map

section

set_option autoImplicit false

namespace RSGRecognition.FormulaEncoding

end RSGRecognition.FormulaEncoding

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

end RSGPaper.EIGLinearRuntime

end

section

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace RSGPaper.VIGNumericVertices

open RSGRecognition
open RSGPaper.VIGSATParser
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem productList_poly {A B C : Type} [Coding A] [Coding B] [Coding C] [Inhabited A]
    [Inhabited B] {as : C → List A} {bs : C → List B} (ha : Poly as) (hb : Poly bs) :
    Poly (fun x => List.product (as x) (bs x)) := by
  unfold List.product
  apply Poly.list_flatMap _ ha
  exact Poly.list_map (by fun_prop) (hb.comp Poly.fst)

end RSGPaper.VIGNumericVertices

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime
open RSGPaper.VIGNumericVertices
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
set_option maxHeartbeats 1650000

namespace RSGPaper.ColorRemovalNumeric

open RSGRecognition
open ChartNumericInput
open OAI.MetricKMedian.Binary.Automatic
open EIGNumericBits
open VIGSATParser (list_all_poly)

@[fun_prop] theorem absent_poly : Poly (fun x : ℕ × List ℕ => absent x.1 x.2) := by
  have eq : Poly (fun x : (ℕ × List ℕ) × ℕ => !decide (x.1.1 = x.2)) :=
    Poly.bool_not.comp (Poly.nat_eq_comp (Poly.fst.comp Poly.fst) Poly.snd)
  exact list_all_poly eq Poly.snd

@[fun_prop] theorem avoids_poly : Poly (fun x : ℕ × List ℕ × List ℕ => avoids x.1 x.2.1 x.2.2) := by
  have check : Poly (fun x : (ℕ × List ℕ × List ℕ) × ℕ => absent (x.1.1 ^^^ x.2) x.1.2.2) := by
    unfold absent
    have terms : Poly (fun x : (ℕ × List ℕ × List ℕ) × ℕ => (x.1.1 ^^^ x.2,x.1.2.2)) := by fun_prop
    exact absent_poly.comp terms
  exact list_all_poly check (Poly.fst.comp Poly.snd)

@[fun_prop] theorem admissible_poly : Poly (fun x : Data × ℕ => admissible x.1 x.2) := by
  have check : Poly (fun x : (Data × ℕ) × ℕ => avoids (x.1.2 ^^^ x.2) x.1.1.2.1 x.1.1.2.2) := by
    have terms : Poly (fun x : (Data × ℕ) × ℕ => (x.1.2 ^^^ x.2,x.1.1.2.1,x.1.1.2.2)) := by fun_prop
    exact avoids_poly.comp terms
  exact list_all_poly check (Poly.fst.comp Poly.fst)

@[fun_prop] theorem anchor_poly : Poly anchor := by
  have check : Poly (fun x : Input × ℕ => admissible x.1.2 x.2) :=
    admissible_poly.comp ((Poly.snd.comp Poly.fst).pair Poly.snd)
  exact Poly.list_findIdx check (Poly.list_indices.comp Poly.fst)

variable {t : ℕ}

end RSGPaper.ColorRemovalNumeric

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.ColorRemovalNumericStep

open RSGRecognition
open ChartNumericInput
open ColorRemovalNumeric
open OAI.MetricKMedian.Binary.Automatic
open EIGNumericBits

@[fun_prop] theorem sums_poly : Poly sums := by
  unfold sums
  exact Poly.list_map (f := fun (_ : List ℕ) (p : ℕ × ℕ) => p.1 ^^^ p.2) (by fun_prop)
    (VIGNumericVertices.productList_poly Poly.identity Poly.identity)

@[fun_prop] theorem excluded_poly : Poly (fun x : List ℕ × List ℕ => excluded x.1 x.2) := by
  unfold excluded
  fun_prop

@[fun_prop] theorem added_poly : Poly (fun x : ℕ × List ℕ => added x.1 x.2) := by
  unfold added
  exact Poly.list_map (f := fun x : ℕ × List ℕ => fun (o : ℕ) => x.1 ^^^ o) (by fun_prop) Poly.snd

@[fun_prop] theorem plant_poly : Poly plant := by
  unfold plant
  fun_prop

variable {t : ℕ}

end RSGPaper.ColorRemovalNumericStep

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.ColorRemovalNumericFold

open RSGRecognition
open ChartNumericInput
open ColorRemovalNumeric
open ColorRemovalNumericStep
open ColorRemovalRigidity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem offsets_poly : Poly offsets := by
  unfold offsets
  fun_prop

@[fun_prop] theorem advance_poly : Poly advance := by
  unfold advance
  fun_prop

private theorem xor_length (a b : ℕ) : (a ^^^ b).bits.length ≤ a.bits.length + b.bits.length := by
  rw [Nat.size_eq_bits_len,Nat.size_eq_bits_len,Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  exact Nat.xor_lt_two_pow (Nat.size_le.mp (by omega)) (Nat.size_le.mp (by omega))

private theorem anchor_length (input : ColorRemovalNumeric.Input) :
    (anchor input).bits.length ≤ input.1.length := by
  have cap : anchor input ≤ input.1.length := by
    unfold anchor
    exact List.findIdx_le_length.trans_eq List.length_range
  rw [Nat.size_eq_bits_len]
  exact (Nat.size_le.mpr (show anchor input < 2 ^ anchor input from Nat.lt_two_pow_self)).trans cap

private theorem append_length (left right : List ℕ) :
    (encodeList Nat.bits (left++right)).length =
      (encodeList Nat.bits left).length + (encodeList Nat.bits right).length := by
  rw [EncodedList.append,List.length_append]

private theorem extra_length (a : ℕ) (step : StepCode) :
    (encodeList Nat.bits (ColorRemovalNumericStep.added a (offsets step))).length ≤
      4*a.bits.length + 2*step.2.bits.length + 2 := by
  obtain ⟨flag,k⟩ := step
  cases flag
  · simp only [offsets,if_false, Bool.false_eq_true,ColorRemovalNumericStep.added,List.map_cons,List.map_nil,Nat.xor_zero,
      EncodedList.cons_length]
    change 2*a.bits.length + 1 + 0 ≤ 4*a.bits.length + 2*k.bits.length + 2
    omega
  · simp only [offsets,if_true,ColorRemovalNumericStep.added,List.map_cons,List.map_nil,Nat.xor_zero,EncodedList.cons_length]
    have sum := xor_length a k
    change 2*a.bits.length + 1 + (2*(a ^^^ k).bits.length + 1 + 0) ≤ 4*a.bits.length + 2*k.bits.length + 2
    omega

private theorem word_code_length (fuel : Word) : (encodeList encodeBool fuel).length = 3*fuel.length := by
  induction fuel with
  | nil => rfl
  | cons b rest ih =>
    rw [EncodedList.cons_length,ih,List.length_cons]
    have bits : (encodeBool b).length = 1 := rfl
    rw [bits]
    omega

theorem advance_size (state : State) (step : Step) :
    (enc (advance (state,step))).length ≤ (enc state).length+4*(2*(enc step).length+1) := by
  let input : ColorRemovalNumeric.Input :=
    (step.1,offsets step.2,state.2,excluded state.1 state.2)
  let newLabels := ColorRemovalNumericStep.added (anchor input) (offsets step.2)
  have growth := (extra_length (anchor input) step.2).trans
    (show 4*(anchor input).bits.length+2*step.2.2.bits.length+2 ≤
      4*step.1.length+2*step.2.2.bits.length+2 from by
        have h := anchor_length input
        change (anchor input).bits.length ≤ step.1.length at h
        omega)
  change (encodeList Nat.bits newLabels).length ≤ 4*step.1.length+2*step.2.2.bits.length+2 at growth
  change (encodePair (encodeList Nat.bits) (encodeList Nat.bits) (state.1,state.2++newLabels)).length ≤
    (encodePair (encodeList Nat.bits) (encodeList Nat.bits) state).length +
      4*(2*(encodePair (encodeList encodeBool) (encodePair encodeBool Nat.bits) step).length+1)
  simp only [encodePair_length,append_length,word_code_length]
  omega

@[fun_prop] theorem fold_poly : Poly (fun x : List Step × State =>
    x.1.foldl (fun state step => advance (state,step)) x.2) :=
  ⟨advance_poly.program.listFoldLinear ([],false,0) 4 advance_size⟩

abbrev RunInput := Word × List ℕ × List ℕ × List StepCode

@[fun_prop] theorem run_poly : Poly (fun x : RunInput => run x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have padded : Poly (fun x : RunInput => x.2.2.2.map fun step => (x.1,step)) :=
    Poly.list_map (f := fun x : RunInput => fun step : StepCode => (x.1,step)) (by fun_prop) (by fun_prop)
  have initial : Poly (fun x : RunInput => ((x.2.1,x.2.2.1) : State)) := by fun_prop
  exact Poly.snd.comp (fold_poly.comp (padded.pair initial))

variable {t : ℕ}

end RSGPaper.ColorRemovalNumericFold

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

end RSGPaper.QuarticCompilerSizes

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericField

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open EIGRawCoefficients
open OAI.MetricKMedian.Binary.Automatic
open VIGSATParser (list_all_poly)
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem indices_poly : Poly indices := Poly.list_indices

@[fun_prop] theorem bits_poly : Poly (fun x : Width × ℕ => bits x.1 x.2) := by
  unfold bits
  exact Poly.list_map (f := fun (x : Width × ℕ) i => x.2.testBit i)
    (by fun_prop) (indices_poly.comp Poly.fst)

@[fun_prop] theorem power_poly : Poly (fun x : Width × ℕ => power x.1 x.2) := by
  unfold power
  exact powerOfTwo_poly.comp parser_take_poly

attribute [local irreducible] product monic

end RSGPaper.QuarticNumericField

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

@[fun_prop] theorem splice_poly : Poly (fun x : Word × ℕ × ℕ × ℕ =>
    splice x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold splice
  fun_prop

@[fun_prop] theorem splice_comp {A : Type} [Coding A] {fuel : A → Word} {width low upper : A → ℕ}
    (hF : Poly fuel) (hW : Poly width) (hL : Poly low) (hU : Poly upper) :
    Poly (fun x => splice (fuel x) (width x) (low x) (upper x)) :=
  splice_poly.comp (hF.pair (hW.pair (hL.pair hU)))

end RSGPaper.QuarticNumericLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticNumericChart

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticCompilerSizes
open QuarticNumericLayout
open ChartNumericInput
open QuarticVertexNumbers
open QuarticUncoloredChart
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem posDim_poly : Poly posDim := by unfold posDim; fun_prop

@[fun_prop] theorem labDim_poly : Poly labDim := by unfold labDim; fun_prop

@[fun_prop] theorem sideDim_poly : Poly sideDim := by unfold sideDim; fun_prop

@[fun_prop] theorem codes_poly : Poly codes := by
  unfold codes
  exact boundedRange_poly.comp (Poly.fst.pair (cap_comp Poly.fst (by fun_prop)))

@[fun_prop] theorem position_poly : Poly (fun x : Shape × ℕ => position x.1 x.2) := by
  unfold position
  exact div_comp Poly.snd (cap_comp (Poly.fst.comp Poly.fst) (by fun_prop))

@[fun_prop] theorem label_poly : Poly (fun x : Shape × ℕ => label x.1 x.2) := by
  unfold label
  exact mod_comp Poly.snd (cap_comp (Poly.fst.comp Poly.fst) (by fun_prop))

@[fun_prop] theorem unflatten_poly : Poly (fun x : Shape × ℕ => unflatten x.1 x.2) := by
  unfold unflatten
  have fuel : Poly (fun x : Shape × ℕ => x.1.1) := Poly.fst.comp Poly.fst
  have p := posDim_poly.comp (Poly.fst : Poly (Prod.fst : Shape × ℕ → Shape))
  have l := labDim_poly.comp (Poly.fst : Poly (Prod.fst : Shape × ℕ → Shape))
  have f := sideDim_poly.comp (Poly.fst : Poly (Prod.fst : Shape × ℕ → Shape))
  exact (slice_comp fuel (OAI.MetricKMedian.Binary.Automatic.Poly.const 0) p position_poly).pair
    ((slice_comp fuel (OAI.MetricKMedian.Binary.Automatic.Poly.const 0) l label_poly).pair
      ((testBit_comp position_poly p).pair (slice_comp fuel l f label_poly)))

@[fun_prop] theorem boolCode_poly : Poly Bool.toNat := by
  exact ⟨(Poly.ite Poly.identity (OAI.MetricKMedian.Binary.Automatic.Poly.const 1) (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)).program.congr _
    (fun b => by cases b <;> rfl)⟩

@[fun_prop] theorem flatten_poly : Poly (fun x : Shape × RawVertex => flatten x.1 x.2) := by
  unfold flatten
  have fuel : Poly (fun x : Shape × RawVertex => x.1.1) := Poly.fst.comp Poly.fst
  have d := posDim_poly.comp (Poly.fst : Poly (Prod.fst : Shape × RawVertex → Shape))
  have r := labDim_poly.comp (Poly.fst : Poly (Prod.fst : Shape × RawVertex → Shape))
  have side : Poly (fun x : Shape × RawVertex => x.2.2.2.1.toNat) :=
    boolCode_poly.comp (by fun_prop)
  have p := splice_comp fuel d (Poly.fst.comp Poly.snd) side
  have l : Poly (fun x : Shape × RawVertex => splice x.1.1 (labDim x.1) x.2.2.1 x.2.2.2.2) :=
    splice_comp fuel r (by fun_prop) (by fun_prop)
  exact splice_comp fuel (by fun_prop) l p

@[fun_prop] theorem row_poly : Poly (fun x : Shape × ℕ => row x.1 x.2) := by
  unfold row
  have fuel : Poly (fun x : Shape × ℕ => x.1.1) := Poly.fst.comp Poly.fst
  have p : Poly (fun x : Shape × ℕ => x.1.1.take (posDim x.1+1)) :=
    parser_take_poly.comp (fuel.pair (by fun_prop))
  have l : Poly (fun x : Shape × ℕ => x.1.1.take (labDim x.1+sideDim x.1)) :=
    parser_take_poly.comp (fuel.pair (by fun_prop))
  exact Poly.list_append.comp ((QuarticNumericField.bits_poly.comp (p.pair position_poly)).pair
    (QuarticNumericField.bits_poly.comp (l.pair label_poly)))

end RSGPaper.QuarticNumericChart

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
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticNumericLists

open RSGRecognition
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open VIGSATParser (list_all_poly)
open QMCNumericRuntime (parser_reverse_poly)

variable {A : Type}

theorem equal_poly [Coding A] [Inhabited A] [BEq A] (h : Poly (fun p : A × A => p.1 == p.2)) :
    Poly (fun p : List A × List A => equal p.1 p.2) := by
  unfold equal
  let B := (List A × List A) × ℕ
  have test : Poly (fun x : B => (x.1.1[x.2]?.getD default == x.1.2[x.2]?.getD default)) :=
    h.comp ((Poly.list_getD_comp default (Poly.fst.comp Poly.fst) Poly.snd).pair
      (Poly.list_getD_comp default (Poly.snd.comp Poly.fst) Poly.snd))
  have all := list_all_poly (p := fun (p : List A × List A) i => p.1[i]?.getD default == p.2[i]?.getD default)
    test (Poly.list_indices.comp Poly.fst)
  have same : Poly (fun p : List A × List A => decide (p.1.length=p.2.length)) :=
    Poly.nat_eq_comp (Poly.list_length.comp Poly.fst) (Poly.list_length.comp Poly.snd)
  exact Poly.bool_and.comp (same.pair all)

end RSGPaper.QuarticNumericLists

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

@[fun_prop] theorem support_poly : Poly (fun x : Base × Difference => support x.1 x.2.1 x.2.2) := by
  unfold support
  let A := (Base × Difference) × ℕ
  have p : Poly (fun x : A => factorValue x.1.1.1 x.1.1.2.1 x.2 x.1.2.1) :=
    factorValue_poly.comp (g := fun x : A => (x.1.1.1,x.1.1.2.1,x.2,x.1.2.1)) (by (try dsimp [A]); fun_prop)
  have l : Poly (fun x : A => factorValue x.1.1.1 x.1.1.2.2 x.2 x.1.2.2) :=
    factorValue_poly.comp (g := fun x : A => (x.1.1.1,x.1.1.2.2,x.2,x.1.2.2)) (by (try dsimp [A]); fun_prop)
  have check : Poly (fun x : A => !(decide (factorValue x.1.1.1 x.1.1.2.1 x.2 x.1.2.1=0)) ||
      decide (factorValue x.1.1.1 x.1.1.2.2 x.2 x.1.2.2=0)) :=
    Poly.bool_or.comp ((Poly.bool_not.comp (Poly.nat_eq_comp p (OAI.MetricKMedian.Binary.Automatic.Poly.const 0))).pair
      (Poly.nat_eq_comp l (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)))
  exact list_all_poly (p := fun (x : Base × Difference) i =>
    !(decide (factorValue x.1.1 x.1.2.1 i x.2.1=0)) || decide (factorValue x.1.1 x.1.2.2 i x.2.2=0))
    check (OAI.MetricKMedian.Binary.Automatic.Poly.const (List.range 16))

@[fun_prop] theorem dot_poly : Poly (fun x : Word × ℕ × ℕ => dot x.1 x.2.1 x.2.2) := by
  unfold dot
  exact xorSum_poly.comp (Poly.list_map (f := fun (x : Word × ℕ × ℕ) i => x.2.1.testBit i && x.2.2.testBit i)
    (by fun_prop) (Poly.list_indices.comp Poly.fst))

@[fun_prop] theorem labelFuel_poly : Poly labelFuel :=
  parser_take_poly.comp (Poly.fst.pair labDim_poly)

@[fun_prop] theorem evaluateRows_poly : Poly (fun x : Word × ℕ × List ℕ => evaluateRows x.1 x.2.1 x.2.2) := by
  unfold evaluateRows
  exact Poly.list_map (f := fun (x : Word × ℕ × List ℕ) i => dot x.1 x.2.1 i)
    (dot_poly.comp (g := fun x : (Word × ℕ × List ℕ) × ℕ => (x.1.1,x.1.2.1,x.2)) (by fun_prop))
    (Poly.snd.comp Poly.snd)

@[fun_prop] theorem stepIndex_poly : Poly (fun x : List Step × ℕ => stepIndex x.1 x.2) := by
  unfold stepIndex
  exact Poly.list_findIdx (f := fun (x : List Step × ℕ) step => decide (step.1=x.2))
    (by fun_prop) Poly.fst

abbrev Request := Base × List Step × Difference

@[fun_prop] theorem lookup_poly : Poly (fun x : Request => lookup x.1 x.2.1 x.2.2) := by
  unfold lookup
  have i := stepIndex_poly.comp (g := fun x : Request => (x.2.1,x.2.2.1)) (by fun_prop)
  have len : Poly (fun x : Request => x.2.1.length) := Poly.list_length.comp (Poly.fst.comp Poly.snd)
  let no : OptionalKey := (false,0,[])
  have good : Poly (fun x : Request => support x.1 x.2.2.1 x.2.2.2) :=
    support_poly.comp (Poly.fst.pair (Poly.snd.comp Poly.snd))
  have rows := Poly.snd.comp (Poly.list_getD_comp ((0,[]) : Step) (Poly.fst.comp Poly.snd) i)
  have values := evaluateRows_poly.comp ((labelFuel_poly.comp Poly.fst).pair ((Poly.snd.comp (Poly.snd.comp Poly.snd)).pair rows))
  have yes : Poly (fun x : Request => (true,x.2.2.1,evaluateRows (labelFuel x.1) x.2.2.2
      ((x.2.1[stepIndex x.2.1 x.2.2.1]?.getD (0,[])).2))) :=
    (OAI.MetricKMedian.Binary.Automatic.Poly.const true).pair ((Poly.fst.comp (Poly.snd.comp Poly.snd)).pair values)
  exact Poly.ite_prop (Poly.nat_lt_comp i len) (Poly.ite good yes (OAI.MetricKMedian.Binary.Automatic.Poly.const no)) (OAI.MetricKMedian.Binary.Automatic.Poly.const no)

@[fun_prop] theorem keyEq_poly : Poly (fun x : Key × Key => keyEq x.1 x.2) := by
  unfold keyEq
  exact Poly.bool_and.comp ((Poly.nat_eq_comp (Poly.fst.comp Poly.fst) (Poly.fst.comp Poly.snd)).pair
    ((QuarticNumericLists.equal_poly boolEq_poly).comp ((Poly.snd.comp Poly.fst).pair (Poly.snd.comp Poly.snd))))

@[fun_prop] theorem classNumber_poly : Poly (fun x : List Key × OptionalKey => classNumber x.1 x.2) := by
  unfold classNumber
  let B := List Key × OptionalKey
  have read : Poly (fun x : B × Key => keyEq x.1.2.2 x.2) :=
    keyEq_poly.comp ((Poly.snd.comp (Poly.snd.comp Poly.fst)).pair Poly.snd)
  have i := Poly.list_findIdx (f := fun (x : B) k => keyEq x.2.2 k) read Poly.fst
  exact Poly.ite (Poly.fst.comp Poly.snd) ((Poly.nat_lt_comp i (Poly.list_length.comp Poly.fst)).pair i)
    (OAI.MetricKMedian.Binary.Automatic.Poly.const (false,0))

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

@[fun_prop] theorem positions_poly : Poly positions := by
  unfold positions
  exact boundedRange_poly.comp (Poly.fst.pair (cap_comp Poly.fst posDim_poly))

end RSGPaper.QuarticNumericKernel

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.QuarticNumericOutput

open RSGRecognition
open EIGNumericRuntime
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem unary_poly : Poly unary := by
  unfold unary
  exact Poly.list_append.comp ((Poly.list_map (f := fun (_ : Word) (_ : Bool) => true)
    (Automatic.Poly.const true) Poly.identity).pair (Automatic.Poly.const [false]))

theorem unary_length (source : Word) : unary source = List.replicate source.length true ++ [false] := by
  induction source with
  | nil => rfl
  | cons x xs ih => simpa only [unary,List.map_cons,List.cons_append,List.length_cons,List.replicate_succ] using congrArg (true :: ·) ih

@[fun_prop] theorem flatten_poly : Poly flatten := by
  unfold flatten
  have data := Poly.list_flatMap (f := fun (_ : List Word) (a : Word) => a) Poly.snd Poly.identity
  exact ⟨data.program.congr _ (fun _ => List.flatMap_id')⟩

@[fun_prop] theorem graph_poly : Poly graph := by
  unfold graph
  exact Poly.list_append.comp ((unary_poly.comp
    (Poly.list_map (f := fun (_ : List Word) (_ : Word) => false) (Automatic.Poly.const false) Poly.identity)).pair flatten_poly)

@[fun_prop] theorem chart_poly : Poly (fun x : Word × Word × List Word => chart x.1 x.2.1 x.2.2) := by
  unfold chart
  fun_prop

@[fun_prop] theorem perms_poly : Poly perms := graph_poly

@[fun_prop] theorem frame_poly : Poly frame := by
  have eq : frame = fun w => unary w ++ w := by
    funext w
    rw [unary_length,frame]
  rw [eq]
  exact Poly.list_append.comp (unary_poly.pair Poly.identity)

@[fun_prop] theorem wire_poly : Poly (fun x : Word × Word × Word => wire x.1 x.2.1 x.2.2) := by
  unfold wire
  fun_prop

end RSGPaper.QuarticNumericOutput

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

@[fun_prop] theorem profileAt_poly : Poly (fun x : Shape × ℕ × Word => profileAt x.1 x.2.1 x.2.2) := by
  unfold profileAt
  let A := Shape × ℕ × Word
  have address : Poly (fun x : A × ℕ => matrixAddress (base x.1.1) x.1.2.1 x.2) :=
    matrixAddress_poly.comp (g := fun x : A × ℕ => (base x.1.1,x.1.2.1,x.2)) (by (try dsimp [A]); fun_prop)
  have read := Poly.list_getD_comp false (Poly.snd.comp (Poly.snd.comp Poly.fst)) address
  have rows := Poly.list_indices.comp ((QuarticNumericPalette.labelFuel_poly.comp base_poly).comp
    (Poly.fst : Poly (Prod.fst : A → Shape)))
  exact bits_value_poly.comp (Poly.list_map (f := fun (x : A) j =>
    x.2.2[matrixAddress (base x.1) x.2.1 j]?.getD false) read rows)

@[fun_prop] theorem directions_poly : Poly directions := by
  unfold directions
  exact Poly.list_map (f := fun (_ : Shape) p => ((0,p,0,[]) : Generator)) (by fun_prop)
    (positions_poly.comp base_poly)

@[fun_prop] theorem kernel_poly : Poly kernel := by
  unfold kernel
  exact Poly.list_map (f := fun (_ : List Word) b => ((1,0,0,b) : Generator)) (by fun_prop) Poly.identity

@[fun_prop] theorem sideCodes_poly : Poly sideCodes := by
  unfold sideCodes
  exact boundedRange_poly.comp (Poly.fst.pair (cap_comp Poly.fst sideDim_poly))

@[fun_prop] theorem sideActions_poly : Poly sideActionsWithCap := by
  unfold sideActionsWithCap
  have left := Poly.list_map (f := fun (_ : Shape) l => ((2,l,0,[]) : Generator))
    (by fun_prop) sideCodes_poly
  have right := Poly.list_map (f := fun (_ : Shape) r => ((2,0,r,[]) : Generator))
    (by fun_prop) sideCodes_poly
  have swap : Poly (fun _ : Shape => ([(3,0,0,[])] : List Generator)) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.const _
  exact Poly.list_append.comp (swap.pair (Poly.list_append.comp (left.pair right)))

@[fun_prop] theorem emission_poly : Poly (fun x : Shape × List Word => emissionWithCap x.1 x.2) := by
  unfold emissionWithCap
  fun_prop

@[fun_prop] theorem move_poly : Poly (fun x : Shape × Generator × RawVertex => move x.1 x.2.1 x.2.2) := by
  unfold move
  let A := Shape × Generator × RawVertex
  have f : Poly (fun x : A => profileAt x.1 x.2.2.1 x.2.1.2.2.2) :=
    profileAt_poly.comp (g := fun x : A => (x.1,x.2.2.1,x.2.1.2.2.2)) (by (try dsimp [A]); fun_prop)
  have profile : Poly (fun x : A => (x.2.2.1,x.2.2.2.1 ^^^ profileAt x.1 x.2.2.1 x.2.1.2.2.2,x.2.2.2.2)) :=
    (by (try dsimp [A]); fun_prop : Poly (fun x : A => x.2.2.1)).pair
      ((xorNat_comp (by (try dsimp [A]); fun_prop) f).pair (by (try dsimp [A]); fun_prop))
  have sideBit : Poly (fun x : A => x.2.2.2.2.1 ^^ decide (x.2.1.1=3)) :=
    EIGLinearRuntime.xor_poly.comp (g := fun x : A => (x.2.2.2.2.1,decide (x.2.1.1=3))) (by (try dsimp [A]); fun_prop)
  have sideOffset : Poly (fun x : A => if x.2.2.2.2.1 then x.2.1.2.2.1 else x.2.1.2.1) :=
    Poly.ite (by (try dsimp [A]); fun_prop) (by (try dsimp [A]); fun_prop) (by (try dsimp [A]); fun_prop)
  have side : Poly (fun x : A => (x.2.2.1,x.2.2.2.1,x.2.2.2.2.1 ^^ decide (x.2.1.1=3),
      x.2.2.2.2.2 ^^^ (if x.2.2.2.2.1 then x.2.1.2.2.1 else x.2.1.2.1))) :=
    (by (try dsimp [A]); fun_prop : Poly (fun x : A => x.2.2.1)).pair
      ((by (try dsimp [A]); fun_prop : Poly (fun x : A => x.2.2.2.1)).pair
        (sideBit.pair (xorNat_comp (by (try dsimp [A]); fun_prop) sideOffset)))
  exact Poly.ite_prop (by (try dsimp [A]); fun_prop) (by (try dsimp [A]); fun_prop) (Poly.ite_prop (by (try dsimp [A]); fun_prop) profile side)

@[fun_prop] theorem image_poly : Poly (fun x : Shape × Generator × ℕ => image x.1 x.2.1 x.2.2) := by
  unfold image
  let A := Shape × Generator × ℕ
  have read : Poly (fun x : A => unflatten x.1 x.2.2) :=
    unflatten_poly.comp (Poly.fst.pair (Poly.snd.comp Poly.snd))
  exact flatten_poly.comp (Poly.fst.pair
    (move_poly.comp (Poly.fst.pair ((Poly.fst.comp Poly.snd).pair read))))

end RSGPaper.QuarticNumericGenerators

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericPlanting

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticCompilerSizes
open QuarticNumericField
open ChartNumericInput
open ColorRemovalNumericFold
open ColorRemovalNumericPalette
open ColorRemovalWordPlan
open ColorRemovalRigidity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem repeat_poly {A : Type} [Coding A] [Inhabited A] :
    Poly (fun x : Word × ℕ × A => replicateBounded x.1 x.2.1 x.2.2) := by
  unfold replicateBounded
  exact Poly.list_map (f := fun (x : Word × ℕ × A) (_ : ℕ) => x.2.2) (by fun_prop)
    (boundedRange_poly.comp (Poly.fst.pair (Poly.fst.comp Poly.snd)))

@[fun_prop] theorem widthFuel_poly : Poly widthFuel :=
  parser_take_poly.comp (Poly.fst.pair (Poly.snd.comp Poly.snd))

@[fun_prop] theorem basis_poly : Poly basis := by
  unfold basis
  exact Poly.list_map (f := fun x i => power (widthFuel x) i)
    (power_poly.comp ((widthFuel_poly.comp Poly.fst).pair Poly.snd)) (indices_poly.comp widthFuel_poly)

@[fun_prop] theorem schedule_poly : Poly schedule := by
  unfold schedule
  have step : Poly (fun x : Config × ℕ => (true,power (widthFuel x.1) x.2)) :=
    (Automatic.Poly.const true).pair (power_poly.comp ((widthFuel_poly.comp Poly.fst).pair Poly.snd))
  have part : Poly (fun x : Config × ℕ => replicateBounded x.1.1 (x.2+3) (true,power (widthFuel x.1) x.2)) :=
    repeat_poly.comp ((Poly.fst.comp Poly.fst).pair ((by fun_prop : Poly (fun x : Config × ℕ => x.2+3)).pair step))
  exact Poly.list_flatMap (f := fun x i => replicateBounded x.1 (i+3) (true,power (widthFuel x) i))
    part (indices_poly.comp widthFuel_poly)

@[fun_prop] theorem base_poly : Poly base := by
  unfold base
  exact run_poly.comp ((Poly.fst.comp Poly.snd).pair (basis_poly.pair ((Automatic.Poly.const [0]).pair schedule_poly)))

@[fun_prop] theorem bin_poly : Poly (fun x : Config × ℕ => bin x.1 x.2) := by
  unfold bin
  have steps : Poly (fun x : Config × ℕ => replicateBounded x.1.1 (x.2+1) ((false,0) : StepCode)) :=
    repeat_poly.comp ((Poly.fst.comp Poly.fst).pair
      ((by fun_prop : Poly (fun x : Config × ℕ => x.2+1)).pair (Automatic.Poly.const ((false,0) : StepCode))))
  exact run_poly.comp ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair
    ((basis_poly.comp Poly.fst).pair ((base_poly.comp Poly.fst).pair steps)))

end RSGPaper.QuarticNumericPlanting

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

namespace RSGPaper.QuarticNumericEmit

open RSGRecognition
open EIGNumericBits
open QuarticNumericChart
open QuarticNumericGenerators
open QuarticNumericOutput
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem color_poly : Poly (fun x : Coloring × ℕ × ℕ => color x.1 x.2.1 x.2.2) := by
  unfold color
  let A := Coloring × ℕ × ℕ
  have b : Poly (fun x : A => base x.1.1) := base_poly.comp (Poly.fst.comp Poly.fst)
  have ss : Poly (fun x : A => x.1.2.2.1) := by (try dsimp [A]); fun_prop
  have key := QuarticNumericPalette.lookup_poly.comp (b.pair (ss.pair Poly.snd))
  exact QuarticNumericPalette.classNumber_poly.comp ((by (try dsimp [A]); fun_prop : Poly (fun x : A => x.1.2.2.2)).pair key)

@[fun_prop] theorem linked_poly : Poly (fun x : Coloring × RawVertex × RawVertex => linked x.1 x.2.1 x.2.2) := by
  unfold linked
  let A := Coloring × RawVertex × RawVertex
  have p : Poly (fun x : A => x.2.1.1 ^^^ x.2.2.1) := by (try dsimp [A]); fun_prop
  have l : Poly (fun x : A => x.2.1.2.1 ^^^ x.2.2.2.1) := by (try dsimp [A]); fun_prop
  have c := color_poly.comp (Poly.fst.pair (p.pair l))
  have fiber : Poly (fun x : A => x.2.1.2.2.2 ^^^ x.2.2.2.2.2) := by (try dsimp [A]); fun_prop
  have bin := QuarticNumericPlanting.bin_poly.comp ((by (try dsimp [A]); fun_prop : Poly (fun x : A => x.1.2.1)).pair
    (Poly.snd.comp c))
  exact Poly.bool_and.comp ((Poly.fst.comp c).pair (Poly.bool_not.comp (ColorRemovalNumeric.absent_poly.comp (fiber.pair bin))))

@[fun_prop] theorem adjacent_poly : Poly (fun x : Coloring × RawVertex × RawVertex => adjacent x.1 x.2.1 x.2.2) := by
  unfold adjacent
  let A := Coloring × RawVertex × RawVertex
  have side : Poly (fun x : A => x.2.1.2.2.1 == x.2.2.2.2.1) :=
    VIGSATParser.boolEq_poly.comp (g := fun x : A => (x.2.1.2.2.1,x.2.2.2.2.1)) (by (try dsimp [A]); fun_prop)
  have baseSame : Poly (fun x : A => decide (x.2.1.1=x.2.2.1) && decide (x.2.1.2.1=x.2.2.2.1)) := by (try dsimp [A]); fun_prop
  exact Poly.bool_or.comp ((Poly.bool_and.comp (baseSame.pair (Poly.bool_not.comp side))).pair
    (Poly.bool_and.comp (side.pair linked_poly)))

@[fun_prop] theorem adjacency_poly : Poly (fun x : Coloring × ℕ × ℕ => adjacency x.1 x.2.1 x.2.2) := by
  unfold adjacency
  let A := Coloring × ℕ × ℕ
  have shape : Poly (fun x : A => x.1.1) := Poly.fst.comp Poly.fst
  have u := unflatten_poly.comp (shape.pair (Poly.fst.comp Poly.snd))
  have v := unflatten_poly.comp (shape.pair (Poly.snd.comp Poly.snd))
  exact adjacent_poly.comp (Poly.fst.pair (u.pair v))

@[fun_prop] theorem graphRows_poly : Poly graphRows := by
  unfold graphRows
  have term : Poly (fun x : (Coloring × ℕ) × ℕ => adjacency x.1.1 x.1.2 x.2) :=
    adjacency_poly.comp (g := fun x : (Coloring × ℕ) × ℕ => (x.1.1,x.1.2,x.2)) (by fun_prop)
  have one := Poly.list_map (f := fun (x : Coloring × ℕ) j => adjacency x.1 x.2 j)
    term (codes_poly.comp (Poly.fst.comp Poly.fst))
  exact Poly.list_map (f := fun (x : Coloring) i => (codes x.1).map (adjacency x i))
    one (codes_poly.comp Poly.fst)

@[fun_prop] theorem chartBytes_poly : Poly chartBytes := by
  unfold chartBytes
  have p : Poly (fun x : Shape => x.1.take (posDim x+1)) := parser_take_poly.comp (Poly.fst.pair (by fun_prop))
  have l : Poly (fun x : Shape => x.1.take (labDim x+sideDim x)) := parser_take_poly.comp (Poly.fst.pair (by fun_prop))
  exact chart_poly.comp (p.pair (l.pair (Poly.list_map (f := row) row_poly codes_poly)))

@[fun_prop] theorem matrixEntry_poly : Poly (fun x : Shape × Generator × ℕ × ℕ =>
    matrixEntry x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold matrixEntry
  have value := image_poly.comp (g := fun x : Shape × Generator × ℕ × ℕ => (x.1,x.2.1,x.2.2.1)) (by fun_prop)
  exact Poly.nat_eq_comp value (by fun_prop)

@[fun_prop] theorem generatorBytes_poly : Poly (fun x : Shape × Generator => generatorBytes x.1 x.2) := by
  unfold generatorBytes
  let A := (Shape × Generator) × ℕ
  have term : Poly (fun x : A × ℕ => matrixEntry x.1.1.1 x.1.1.2 x.1.2 x.2) :=
    matrixEntry_poly.comp (g := fun x : A × ℕ => (x.1.1.1,x.1.1.2,x.1.2,x.2)) (by (try dsimp [A]); fun_prop)
  have row := Poly.list_map (f := fun (x : A) j => matrixEntry x.1.1 x.1.2 x.2 j)
    term (codes_poly.comp (Poly.fst.comp Poly.fst))
  exact flatten_poly.comp (Poly.list_map (f := fun (x : Shape × Generator) i =>
    (codes x.1).map (matrixEntry x.1 x.2 i)) row (codes_poly.comp Poly.fst))

attribute [local irreducible] generatorBytes graphRows chartBytes
attribute [local irreducible] QuarticNumericOutput.perms QuarticNumericOutput.graph QuarticNumericOutput.wire

theorem certificate_poly : Poly (fun x : Shape × List Generator => certificate x.1 x.2) := by
  change Poly (fun x : Shape × List Generator => perms (x.2.map (generatorBytes x.1)))
  have select : Poly (fun x : (Shape × List Generator) × Generator => (x.1.1,x.2)) :=
    (Poly.fst.comp Poly.fst).pair Poly.snd
  have matrices : Poly (fun x : Shape × List Generator => x.2.map (generatorBytes x.1)) :=
    Poly.list_map (f := fun (x : Shape × List Generator) g => generatorBytes x.1 g)
      (generatorBytes_poly.comp select) Poly.snd
  exact Poly.comp (f := QuarticNumericOutput.perms) (g := fun x : Shape × List Generator => x.2.map (generatorBytes x.1)) perms_poly matrices

theorem encode_poly : Poly (fun x : Coloring × List Generator => encode x.1 x.2) := by
  unfold encode
  let X := Coloring × List Generator
  have coloring : Poly (fun x : X => x.1) := Poly.fst
  have shape : Poly (fun x : X => x.1.1) := Poly.fst.comp coloring
  have tables : Poly (fun x : X => certificate x.1.1 x.2) := certificate_poly.comp (shape.pair Poly.snd)
  have g : Poly (fun x : X => graph (graphRows x.1)) := (graph_poly.comp graphRows_poly).comp coloring
  have c : Poly (fun x : X => chartBytes x.1.1) := chartBytes_poly.comp shape
  exact wire_poly.comp (g.pair (c.pair tables))
end RSGPaper.QuarticNumericEmit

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
attribute [local irreducible] QuarticNumericGenerators.emissionWithCap QuarticNumericKernel.generators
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

attribute [local irreducible] steps labels base

attribute [local irreducible] coloring kernel

@[fun_prop] theorem build_with_generator_cap_poly : Poly buildWithCap :=
  QuarticNumericEmit.encode_poly.comp
    (coloring_poly.pair (QuarticNumericGenerators.emission_poly.comp (shape_poly.pair kernel_poly)))

end RSGPaper.QuarticNumericCompile

end


theorem solution :
OAI.MetricKMedian.Binary.Automatic.Poly RSGPaper.QuarticNumericCompile.buildWithCap := by
  exact RSGPaper.QuarticNumericCompile.build_with_generator_cap_poly
