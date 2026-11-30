-- Prove2me | solution 1 for RSGPaper.QuarticNumericCompile.coloring_poly
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T17:57:19.741151+00:00
-- url     : https://prove2.me/submissions/4e236657-09da-4da4-94a8-6a7c83984619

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

@[fun_prop] theorem labelFuel_poly : Poly (fun x : Word × ℕ => labelFuel x.1 x.2) := by
  unfold labelFuel
  exact parser_take_poly.comp (Poly.fst.pair (cap_comp Poly.fst (labelWidthRaw_poly.comp Poly.snd)))

end RSGPaper.QuarticCompilerSizes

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

theorem equal_correct [Inhabited A] [BEq A] [LawfulBEq A] (xs ys : List A) :
    equal xs ys = true ↔ xs=ys := by
  unfold equal
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · intro ⟨size,read⟩
    exact List.ext_getElem size fun i hi hj => by simpa [hi,hj] using read i hi
  · intro eq
    subst ys
    exact ⟨rfl,fun _ _ => rfl⟩

private theorem any_poly [Coding A] [Inhabited A] [BEq A] (h : Poly (fun p : A × A => p.1 == p.2)) :
    Poly (fun p : List A × A => p.1.any (p.2 == ·)) := by
  let B := (List A × A) × A
  have neg : Poly (fun x : B => !(x.1.2 == x.2)) :=
    Poly.bool_not.comp (h.comp ((Poly.snd.comp Poly.fst).pair Poly.snd))
  have loop := list_all_poly (p := fun (x : List A × A) b => !(x.2 == b)) neg Poly.fst
  let negated := Poly.bool_not.comp loop
  exact ⟨negated.program.congr _ (fun p => by simp [List.all_eq_not_any_not])⟩

@[fun_prop] theorem addUnique_poly [Coding A] [Inhabited A] [BEq A] (h : Poly (fun p : A × A => p.1 == p.2)) :
    Poly (fun p : List A × A => addUnique p.1 p.2) := by
  unfold addUnique
  exact Poly.ite (any_poly h) Poly.fst (Poly.list_cons.comp (Poly.snd.pair Poly.fst))

private theorem addUnique_size [Coding A] [BEq A] (xs : List A) (a : A) :
    (enc (addUnique xs a)).length ≤ (enc xs).length+1*(2*(enc a).length+1) := by
  unfold addUnique
  split
  · omega
  · change (encodeList enc (a::xs)).length ≤ (encodeList enc xs).length+1*(2*(enc a).length+1)
    rw [EncodedList.cons_length]
    omega

theorem dedup_poly [Coding A] [Inhabited A] [BEq A] (h : Poly (fun p : A × A => p.1 == p.2)) :
    Poly (dedup : List A → List A) := by
  let fold := (addUnique_poly h).program.listFoldLinear (default : A) 1 addUnique_size
  have p : Poly (fun xs : List A => xs.foldl addUnique []) :=
    ⟨(Poly.identity.pair (Automatic.Poly.const ([] : List A))).program.comp fold⟩
  exact parser_reverse_poly.comp p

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

@[fun_prop] theorem vertices_poly : Poly vertices := by
  unfold vertices
  exact boundedRange_poly.comp (Poly.fst.pair (cap_comp Poly.fst (by fun_prop)))

@[fun_prop] theorem decode_poly : Poly (fun x : Base × ℕ => decode x.1 x.2) := by
  unfold decode
  have d : Poly (fun x : Base × ℕ => cap x.1.1 (labDim x.1)) :=
    cap_comp (Poly.fst.comp Poly.fst) (labDim_poly.comp Poly.fst)
  exact (div_comp Poly.snd d).pair (mod_comp Poly.snd d)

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

theorem keyEq_correct (a b : Key) : keyEq a b = true ↔ a=b := by
  simp only [keyEq,Bool.and_eq_true,decide_eq_true_eq,QuarticNumericLists.equal_correct,Prod.ext_iff]

private theorem keyBEq_poly : Poly (fun x : Key × Key => x.1 == x.2) :=
  ⟨keyEq_poly.program.congr _ (fun x => Bool.eq_iff_iff.mpr
    ((keyEq_correct x.1 x.2).trans beq_iff_eq.symm))⟩

abbrev PaletteInput := Base × List Step

@[fun_prop] theorem computedKeys_poly : Poly (fun x : PaletteInput => computedKeys x.1 x.2) := by
  unfold computedKeys
  let A := PaletteInput × ℕ
  have desc : Poly (fun x : A => decode x.1.1 x.2) :=
    decode_poly.comp ((Poly.fst.comp Poly.fst).pair Poly.snd)
  have read : Poly (fun x : A => lookup x.1.1 x.1.2 (decode x.1.1 x.2)) :=
    lookup_poly.comp ((Poly.fst.comp Poly.fst).pair ((Poly.snd.comp Poly.fst).pair desc))
  exact Poly.list_map (f := fun (x : PaletteInput) v => lookup x.1 x.2 (decode x.1 v))
    read (vertices_poly.comp Poly.fst)

@[fun_prop] theorem presentKeys_poly : Poly presentKeys := by
  unfold presentKeys
  exact Poly.list_map (f := fun (_ : List OptionalKey) (x : OptionalKey) => x.2) (by fun_prop)
    (Poly.list_filter (f := fun (_ : List OptionalKey) (x : OptionalKey) => x.1) (by fun_prop) Poly.identity)

@[fun_prop] theorem keys_poly : Poly (fun x : PaletteInput => keys x.1 x.2) :=
  (QuarticNumericLists.dedup_poly keyBEq_poly).comp (presentKeys_poly.comp computedKeys_poly)

end RSGPaper.QuarticNumericPalette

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

@[fun_prop] theorem labels_poly : Poly labels :=
  Poly.snd.pair ((labelFuel_poly.comp (Poly.snd.pair side_poly)).pair (labelWidthRaw_poly.comp side_poly))

attribute [local irreducible] steps labels base

@[fun_prop] theorem coloring_poly_proved : Poly coloring :=
  shape_poly.pair (labels_poly.pair (steps_poly.pair (QuarticNumericPalette.keys_poly.comp (base_poly.pair steps_poly))))

attribute [local irreducible] coloring kernel

end RSGPaper.QuarticNumericCompile

end

theorem solution :
OAI.MetricKMedian.Binary.Automatic.Poly RSGPaper.QuarticNumericCompile.coloring := by
  exact RSGPaper.QuarticNumericCompile.coloring_poly_proved
#print axioms solution
