-- Prove2me | solution 1 for RSGPaper.QuarticNumericCompileOutput.exact_with_generator_cap
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T21:09:18.058598+00:00
-- url     : https://prove2.me/submissions/c487329b-753b-4da8-936d-c245e503fa8a

import Definitions.hex_59.hex_25.Def_rsg_quartic_generator_cap
import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Mathlib
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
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
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.Group.Subgroup.Map

section

set_option autoImplicit false

namespace RSGPaper.EIGBinaryAddress

def address (n : ℕ) (bits : Fin n → Bool) : Fin (2 ^ n) := ⟨number n bits, number_lt n bits⟩

def equiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun := address n
  invFun i := bitsOf n i.val
  left_inv a := number_injective n (number_bitsOf n (number n a) (number_lt n a))
  right_inv i := Fin.ext (number_bitsOf n i.val i.isLt)

end RSGPaper.EIGBinaryAddress

end

section

set_option autoImplicit false

namespace RSGPaper.EIGSiteChecks

open EIGAmbientLabel

@[simp] theorem toBool_fromBool (b : Bool) : toBool (fromBool b) = b := by revert b; decide
@[simp] theorem fromBool_toBool (b : Bit) : fromBool (toBool b) = b := by revert b; decide

theorem toBool_injective : Function.Injective toBool :=
  fun _ _ eq => (fromBool_toBool _).symm.trans ((congrArg fromBool eq).trans (fromBool_toBool _))

end RSGPaper.EIGSiteChecks

end

section

set_option autoImplicit false

namespace RSGPaper.EIGLinearSystem

open EIGAmbientLabel
open EIGLinearSolve
open EIGSiteChecks
open scoped BigOperators

theorem toBool_add (a b : Bit) : toBool (a + b) = (toBool a ^^ toBool b) := by revert a b; decide

end RSGPaper.EIGLinearSystem

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime
open RSGPaper.VIGSATParser (bits_poly)

theorem powerOfTwo_value (digits : List Bool) : powerOfTwo digits = 2 ^ digits.length := by
  induction digits with
  | nil => decide
  | cons b xs ih =>
    change Word.value (false :: (xs.map (fun _ => false) ++ [true])) = 2 ^ (xs.length + 1)
    rw [Word.value_cons, ← powerOfTwo, ih, Nat.pow_succ]
    simp [Nat.mul_comm]

theorem boundedRange_eq (fuel : List Bool) {n : ℕ} (enough : n ≤ fuel.length) :
    boundedRange fuel n = List.range n := by
  simp [boundedRange, List.take_range, Nat.min_eq_left enough]

theorem finRange_vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i left right
    simp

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

theorem bitsOf_testBit (n x : ℕ) (i : Fin n) : EIGBinaryAddress.bitsOf n x i = x.testBit i.val := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [EIGBinaryAddress.bitsOf]
    · rw [show (j.succ : Fin (n + 1)).val = j.val + 1 from rfl, Nat.testBit_succ]
      exact ih (x / 2) j

theorem number_testBit (n : ℕ) (xs : Fin n → Bool) (i : Fin n) : (number n xs).testBit i.val = xs i := by
  have inv := congrFun ((equiv n).symm_apply_apply xs) i
  change EIGBinaryAddress.bitsOf n (number n xs) i = _ at inv
  rwa [bitsOf_testBit] at inv

theorem number_xor (n : ℕ) (a b : Fin n → Bool) : number n (fun i => a i ^^ b i) = (number n a ^^^ number n b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases below : i < n
  · let j : Fin n := ⟨i, below⟩
    change (number n _).testBit j.val = ((number n a).testBit j.val ^^ (number n b).testBit j.val)
    rw [number_testBit, number_testBit, number_testBit]
  · have small (bits : Fin n → Bool) : number n bits < 2 ^ i :=
      (number_lt n bits).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt below))
    rw [Nat.testBit_lt_two_pow (small _), Nat.testBit_lt_two_pow (small a), Nat.testBit_lt_two_pow (small b)]
    rfl

end RSGPaper.EIGNumericBits

end

section

set_option autoImplicit false

namespace RSGPaper.ChartNumericInput

open RSGRecognition
open EIGNumericRuntime
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary
open QMCNumericRuntime (parser_take_poly parser_drop_poly)

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => read (chartInstanceWord G isAdj ch)

theorem vectorCode_add {s : ℕ} (u v : Fin s → ZMod 2) :
    vectorCode (u + v) = (vectorCode u ^^^ vectorCode v) := by
  rw [vectorCode, vectorCode, vectorCode, ← EIGNumericBits.number_xor]
  apply congrArg (EIGBinaryAddress.number s)
  funext j
  have xor : ∀ a b : ZMod 2, decide (a + b = 1) = (decide (a = 1) ^^ decide (b = 1)) := by decide
  exact xor _ _

end Correct

end RSGPaper.ChartNumericInput

end

section

set_option autoImplicit false

namespace RSGPaper.MatrixBits

open EIGAmbientLabel
open EIGSiteChecks
open EIGLinearSystem
open EIGRawCoefficients (xorSum)
open OAI.MetricKMedian.Binary.Automatic

theorem ofFn_map_range {A : Type} (n : ℕ) (f : ℕ → A) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  rw [← EIGNumericRuntime.finRange_vals, List.map_map, List.finRange, List.map_ofFn]
  rfl

end RSGPaper.MatrixBits

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.QuarticProfileKernel

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticRootAction
open QuarticLabelAction
open ColorRemovalAction

variable {d r : Channel → ℕ}

theorem rows_read (R : Rules d r) (s : Step d) (z : Labels r) :
    rows R s z = (rowMaps R s).map (fun ℓ => ℓ z) := by
  cases s <;> simp [rows,rowMaps,readLabel,markerLabel,List.map_map,Function.comp_def,smul_eq_mul]

end RSGPaper.QuarticProfileKernel

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticEffectiveChart

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticColoredChart
open QuarticFiniteIndex
open QuarticPaletteGeometry
open ColorRemovalAction

theorem flatten_add (w : ℕ) (x y : (i : Factor) → Pos (width (fun _ => w) i)) :
    flatten w (x+y) = flatten w x+flatten w y := rfl

end RSGPaper.QuarticEffectiveChart

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticVertexNumbers

open ChartNumericInput

variable {U : Type}

theorem vertexIndex_read (ch : BinaryChart U) (v : U) :
    (vertexIndex ch v).val = vectorCode (ch.coord v).2 + 2^ch.r*vectorCode (ch.coord v).1 := rfl

theorem mem_vertices (ch : BinaryChart U) (v : U) : v ∈ vertices ch :=
  List.mem_ofFn.mpr ⟨vertexIndex ch v,(vertexIndex ch).symm_apply_apply v⟩

end RSGPaper.QuarticVertexNumbers

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticCompiledPalette

open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticEffectiveGuards
open QuarticEffectiveSteps
open QuarticGuardTable
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticVertexNumbers
open QuarticEffectivePalette
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

theorem vertexList_all (side : ℕ) (w : VertexAt side) : w ∈ vertexList side := mem_vertices _ w

end RSGPaper.QuarticCompiledPalette

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticGraphSize

open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticColoredChart
open QuarticChannelLayout

theorem sum_width (n : ℕ) : (∑ i : Factor, width (fun _ => n) i) = 14*n+2 := by
  rw [Fintype.sum_sum_type]
  simp [width, Finset.sum_const, Fintype.card_prod]

theorem cube_card (n : ℕ) : Fintype.card (Pos n) = 2^n := by
  simp only [Pos,Fintype.card_fun,ZMod.card,Fintype.card_fin]

theorem product_order (d r : ℕ) :
    Fintype.card (Vertex (fun _ => d) (fun _ => r)) = 2^(14*(d+r)+4) := by
  rw [Fintype.card_congr (chart (fun _ => d) (fun _ => r)).coord]
  change Fintype.card (Pos (∑ i : Factor, width (fun _ => d) i) ×
    Pos (∑ i : Factor, width (fun _ => r) i)) = _
  rw [Fintype.card_prod,cube_card,cube_card,← pow_add,sum_width,sum_width]
  congr 1
  omega

theorem order_from_side (side : ℕ) : Fintype.card (Vertex
    (fun _ => positionWidth (firstWidth side)) (fun _ => labelWidth (dataWidth side) (firstWidth side))) =
    2^coloredExponent side := by
  rw [product_order]
  congr 1
  unfold labelWidth positionWidth firstWidth nativeWidth fieldWidth coloredExponent
  omega

end RSGPaper.QuarticGraphSize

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

theorem cap_eq (fuel : Word) {k : ℕ} (enough : k ≤ fuel.length) : cap fuel k = 2^k := by
  rw [cap,powerOfTwo_value,List.length_take,Nat.min_eq_left enough]

end RSGPaper.QuarticCompilerSizes

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticSufficiency

open RSGRecognition
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticCanonicalWitness
open QuarticProfileKernel
open QuarticGraphColors
open QuarticGraphSteps
open QuarticPalette
open QuarticRootAction
open QuarticCanonicalResidual
open QuarticStepUniqueness (guards_marker)
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

abbrev VertexAt (side : ℕ) := Vertex (fun _ => posWidth side) (fun _ => labWidth side)

end RSGPaper.QuarticSufficiency

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticGraphReduction

open RSGRecognition
open QuarticGuardTable
open QuarticSufficiency
open QuarticCanonicalWitness
open QuarticGraphSize
open QuarticCanonicalProfiles
open QuarticGraphColors
open QuarticGraphSteps (binaryGeometry)
open QuarticUncoloredChart
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

theorem graph_order (side : ℕ) :
    Fintype.card (ColorRemovalGraph.Vertex (VertexAt side) (labelDimension side)) =
      2^(17*coloredExponent side+1) := by
  change Fintype.card (VertexAt side × (Bool × Pos (labelDimension side))) = _
  rw [Fintype.card_prod,order_from_side,Fintype.card_prod,Fintype.card_bool,QuarticGraphSize.cube_card]
  have middle : 2*(2 : ℕ)^labelDimension side = 2^(1+labelDimension side) := by
    rw [pow_add,pow_one]
  rw [middle,← pow_add]
  apply congrArg (fun e : ℕ => (2 : ℕ)^e)
  change coloredExponent side + (1+16*coloredExponent side) = 17*coloredExponent side+1
  omega

end RSGPaper.QuarticGraphReduction

end

section

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

namespace RSGPaper.QuarticEffectiveGraph

open RSGRecognition
open QuarticGuardTable
open QuarticGraphReduction
open QuarticGraphSize
open QuarticCanonicalProfiles
open QuarticGraphSteps
open QuarticChannelLayout
open QuarticUncoloredChart
open QuarticCompiledPalette (VertexAt)
open ColorRemovalAction
open ColorRemovalAutomorphisms
open ColorRemovalGraph

variable {side : ℕ}

attribute [local irreducible] operations QuarticCompiledPalette.raw

private theorem dedup_length {A : Type} [BEq A] (xs : List A) : xs.eraseDups.length ≤ xs.length := by
  cases xs with
  | nil => simp
  | cons a xs =>
    rw [List.eraseDups_cons,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ ((dedup_length _).trans (List.length_filter_le _ xs))
termination_by xs.length
decreasing_by exact lt_of_le_of_lt (List.length_filter_le _ _) (Nat.lt_succ_self _)

theorem colors_bound (clauses : List (Clause side)) : numColors clauses ≤ 2^coloredExponent side := by
  unfold numColors QuarticEffectivePalette.keys
  have flt := List.length_filterMap_le (QuarticCompiledPalette.raw (operations side) clauses)
    (QuarticCompiledPalette.vertexList side)
  have vertexLength : (QuarticCompiledPalette.vertexList side).length = 2^coloredExponent side := by
    let C := QuarticEffectiveChart.chart (posWidth side) (labWidth side)
    change (List.ofFn (QuarticVertexNumbers.vertexIndex C).symm).length = _
    rw [List.length_ofFn]
    change 2^((14*posWidth side+2)+(14*labWidth side+2)) = 2^coloredExponent side
    congr 1
    simp only [posWidth,labWidth,positionWidth,labelWidth,firstWidth,nativeWidth,fieldWidth,coloredExponent]
    omega
  exact (dedup_length _).trans (flt.trans vertexLength.le)

end RSGPaper.QuarticEffectiveGraph

end

section

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000

namespace RSGPaper.QuarticEffectiveExport

open RSGRecognition
open QuarticEffectiveGraph
open QuarticGraphReduction
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGraphSteps
open QuarticEffectiveSteps
open QuarticProfileMatrix
open QuarticGraphColors
open QuarticChannelLayout
open QuarticLabelAction
open ColorRemovalAction
open QuarticCompiledPalette (VertexAt)

variable {side : ℕ}

theorem size (side : ℕ) : vertexCount side = 2^(17*QuarticGraphSize.coloredExponent side+1) := by
  have card := Fintype.card_congr (QuarticVertexNumbers.vertexIndex (chart side))
  rw [Fintype.card_fin,graph_order] at card
  exact card.symm

end RSGPaper.QuarticEffectiveExport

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

def pack {d : ℕ} (x : QuarticBinaryField.Word d) : ℕ := EIGBinaryAddress.number d x

def unpack (d x : ℕ) : QuarticBinaryField.Word d := fun i => x.testBit i.val

theorem power_eq (w : Width) {i : ℕ} (small : i ≤ w.length) : power w i = 2^i := by
  rw [power,powerOfTwo_value,List.length_take,Nat.min_eq_left small]

theorem pack_list {n : ℕ} (x : QuarticBinaryField.Word n) :
    OAI.MetricKMedian.Binary.Word.value (List.ofFn x) = pack x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ,OAI.MetricKMedian.Binary.Word.value_cons,ih]; rfl

theorem index_map {A : Type} (n : ℕ) (f : ℕ → A) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i.val := by
  rw [← finRange_vals,List.map_map]
  simp only [List.finRange,List.map_ofFn,Function.comp_def]

theorem bits_correct (w : Width) (a : ℕ) : bits w a = List.ofFn (unpack w.length a) :=
  index_map w.length a.testBit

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

theorem splice_correct (fuel : Word) {n m : ℕ} (enough : n ≤ fuel.length) (lo : Cube n) (hi : Cube m) :
    splice fuel n (vectorCode lo) (vectorCode hi) = vectorCode ((splitCube n m).symm (lo,hi)) := by
  rw [splice,cap_eq _ enough]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_two_pow_mul_add _ (vectorCode_lt lo)]
  by_cases lower : k < n
  · have total : k < n+m := by omega
    have right := number_testBit (n+m) (fun i => decide (((splitCube n m).symm (lo,hi)) i = 1)) ⟨k,total⟩
    have left := number_testBit n (fun i => decide (lo i = 1)) ⟨k,lower⟩
    change (vectorCode ((splitCube n m).symm (lo,hi))).testBit k = _ at right
    change (vectorCode lo).testBit k = _ at left
    rw [right,left,if_pos lower]
    have fin : (⟨k,total⟩ : Fin (n+m)) = (⟨k,lower⟩ : Fin n).castAdd m := rfl
    have value := congrArg (fun pair : Cube n × Cube m => pair.1 ⟨k,lower⟩)
      ((splitCube n m).apply_symm_apply (lo,hi))
    change ((splitCube n m).symm (lo,hi)) ((⟨k,lower⟩ : Fin n).castAdd m) = _ at value
    rw [fin,value]
  · rw [if_neg lower]
    by_cases total : k < n+m
    · have upper : k-n < m := by omega
      have right := number_testBit (n+m) (fun i => decide (((splitCube n m).symm (lo,hi)) i = 1)) ⟨k,total⟩
      have left := number_testBit m (fun i => decide (hi i = 1)) ⟨k-n,upper⟩
      change (vectorCode ((splitCube n m).symm (lo,hi))).testBit k = _ at right
      change (vectorCode hi).testBit (k-n) = _ at left
      rw [right,left]
      have fin : (⟨k,total⟩ : Fin (n+m)) = (⟨k-n,upper⟩ : Fin m).natAdd n := by apply Fin.ext; simp; omega
      have value := congrArg (fun pair : Cube n × Cube m => pair.2 ⟨k-n,upper⟩)
        ((splitCube n m).apply_symm_apply (lo,hi))
      change ((splitCube n m).symm (lo,hi)) ((⟨k-n,upper⟩ : Fin m).natAdd n) = _ at value
      rw [fin,value]
    · have first : vectorCode hi < 2^(k-n) :=
        (vectorCode_lt hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have other : vectorCode ((splitCube n m).symm (lo,hi)) < 2^k :=
        (vectorCode_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow first,Nat.testBit_lt_two_pow other]

theorem slice_low (fuel : Word) {n m : ℕ} (enough : n ≤ fuel.length) (v : Cube (n+m)) :
    slice fuel 0 n (vectorCode v) = vectorCode ((splitCube n m v).1) := by
  let p := splitCube n m v
  have exactCode := splice_correct fuel enough p.1 p.2
  rw [show (splitCube n m).symm (p.1,p.2) = v from (splitCube n m).symm_apply_apply v] at exactCode
  rw [← exactCode,splice,slice,cap_eq _ (Nat.zero_le _),pow_zero,Nat.div_one,cap_eq _ enough]
  have h := vectorCode_lt p.1
  simp [Nat.add_mod,Nat.mod_eq_of_lt h]
  rfl

theorem slice_high (fuel : Word) {n m : ℕ} (enoughN : n ≤ fuel.length) (enoughM : m ≤ fuel.length) (v : Cube (n+m)) :
    slice fuel n m (vectorCode v) = vectorCode ((splitCube n m v).2) := by
  let p := splitCube n m v
  have exactCode := splice_correct fuel enoughN p.1 p.2
  rw [show (splitCube n m).symm (p.1,p.2) = v from (splitCube n m).symm_apply_apply v] at exactCode
  rw [← exactCode,splice,slice,cap_eq _ enoughN,cap_eq _ enoughM]
  have small : vectorCode p.1 < 2^n := vectorCode_lt p.1
  have pos : 0 < (2 : ℕ)^n := by positivity
  rw [Nat.mul_add_div pos,Nat.div_eq_of_lt small,add_zero]
  exact Nat.mod_eq_of_lt (vectorCode_lt p.2)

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

theorem codeList (x : Shape) (room : 2^(posDim x+1+labDim x+sideDim x) ≤ x.1.length) :
    codes x = List.range (2^(posDim x+1+labDim x+sideDim x)) := by
  have fit : posDim x+1+labDim x+sideDim x ≤ x.1.length := (Nat.lt_two_pow_self).le.trans room
  rw [codes,cap_eq _ fit,boundedRange_eq _ room]

def typed (x : Shape) := extended (QuarticEffectiveChart.chart x.2.1 x.2.2.1) (sideDim x)

private theorem dimensions (x : Shape) :
    (typed x).d = posDim x+1 ∧ (typed x).r = labDim x+sideDim x := ⟨rfl,rfl⟩

theorem positionLabel (x : Shape) (fit : labDim x+sideDim x ≤ x.1.length)
    (v : _) :
    let C := typed x
    let i := (vertexIndex C v).val
    position x i = vectorCode (C.coord v).1 ∧ label x i = vectorCode (C.coord v).2 := by
  let C := typed x
  have below : vectorCode (C.coord v).2 < 2^C.r := vectorCode_lt _
  have positive : 0 < (2 : ℕ)^C.r := by positivity
  have divisor : cap x.1 (labDim x+sideDim x) = 2^C.r := cap_eq _ fit
  change position x (vertexIndex C v).val = _ ∧ label x (vertexIndex C v).val = _
  rw [position,label,vertexIndex_read,divisor]
  constructor
  · rw [Nat.add_comm (vectorCode (C.coord v).2),Nat.mul_add_div positive,Nat.div_eq_of_lt below,add_zero]
  · rw [Nat.add_comm (vectorCode (C.coord v).2),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt below]

private theorem readVector (w : Word) {n : ℕ} (size : w.length = n) (q : Pos n) :
    QuarticNumericField.bits w (vectorCode q) = bitsOf q := by
  rw [QuarticNumericField.bits_correct]
  apply List.ext_getElem
  · simp [size,bitsOf]
  · intro i hi hi'
    simp only [List.getElem_ofFn,QuarticNumericField.unpack,bitsOf]
    have exactInput := number_testBit n (fun j => decide (q j=1)) ⟨i,by simpa [bitsOf] using hi'⟩
    exact exactInput

theorem chart_row (x : Shape) (fit : posDim x+1 ≤ x.1.length) (fitL : labDim x+sideDim x ≤ x.1.length)
    (i : Fin (2^((typed x).d+(typed x).r))) :
    row x i.val = bitsOf ((QuarticVertexNumbers.chart (typed x)).coord i).1 ++
      bitsOf ((QuarticVertexNumbers.chart (typed x)).coord i).2 := by
  let C := typed x
  let v := (vertexIndex C).symm i
  have ve : vertexIndex C v = i := (vertexIndex C).apply_symm_apply i
  have ⟨p,l⟩ := positionLabel x fitL v
  rw [ve] at p l
  unfold row
  rw [p,l,readVector _ (by rw [List.length_take,Nat.min_eq_left fit, (dimensions x).1]),readVector _ (by rw [List.length_take,Nat.min_eq_left fitL, (dimensions x).2])]
  rfl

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

theorem tableAddress_correct (fuel : Word) (d r : ℕ) (room : d ≤ fuel.length)
    (i : Factor) (x : Pos (width (fun _ => d) i)) (c : Fin (width (fun _ => r) i)) :
    tableAddress fuel d r (factorCode i) (vectorCode x) c.val =
      (codedAddresses d r ⟨i,x,c⟩).val := by
  unfold tableAddress
  rw [cap_eq _ room]
  rcases i with ⟨j,b⟩ | b
  · have lower : factorCode (.inl (j,b)) < 14 := by
      unfold factorCode
      have h := j.isLt
      cases b <;> simp [Bool.toNat] <;> omega
    rw [if_pos lower]
    cases b
    · change (2*j.val+0)*(2^d*r)+vectorCode x*r+c.val =
        c.val+r*vectorCode x+(2^d*r)*(0+2*j.val)
      ring
    · change (2*j.val+1)*(2^d*r)+vectorCode x*r+c.val =
        c.val+r*vectorCode x+(2^d*r)*(1+2*j.val)
      ring
  · cases b
    · change (14*(2^d*r)+2*0+vectorCode x) = 14*(2^d*r)+(vectorCode x+2*0)
      ring
    · change (14*(2^d*r)+2*1+vectorCode x) = 14*(2^d*r)+(vectorCode x+2*1)
      ring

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

theorem dedup_correct [BEq A] (xs : List A) : dedup xs = xs.eraseDups := by
  have loop (xs buf : List A) : (xs.foldl addUnique buf).reverse = List.eraseDupsBy.loop (· == ·) xs buf := by
    induction xs generalizing buf with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.foldl_cons,List.eraseDupsBy.loop,addUnique]
      cases buf.any (a == ·) <;> simp [ih]
  exact loop xs []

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

theorem keyEq_correct (a b : Key) : keyEq a b = true ↔ a=b := by
  simp only [keyEq,Bool.and_eq_true,decide_eq_true_eq,QuarticNumericLists.equal_correct,Prod.ext_iff]

end RSGPaper.QuarticNumericPalette

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.QuarticNumericOutput

open RSGRecognition
open EIGNumericRuntime
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

theorem unary_length (source : Word) : unary source = List.replicate source.length true ++ [false] := by
  induction source with
  | nil => rfl
  | cons x xs ih => simpa only [unary,List.map_cons,List.cons_append,List.length_cons,List.replicate_succ] using congrArg (true :: ·) ih

theorem graph_correct {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj) :
    graph (List.ofFn (fun i : Fin n => List.ofFn fun j : Fin n => @decide (G.Adj i j) (adj i j))) = graphWord G adj := by
  simp only [graph,unary_length,List.length_map,List.length_ofFn,flatten,graphWord,List.append_assoc]

theorem chart_correct {n : ℕ} (C : BinaryChart (Fin n)) (d r : Word) (hd : d.length = C.d) (hr : r.length = C.r) :
    chart d r (List.ofFn (fun i : Fin n => bitsOf (C.coord i).1 ++ bitsOf (C.coord i).2)) = chartWord C := by
  simp only [chart,unary_length,hd,hr,flatten,chartWord,List.append_assoc]

theorem perms_correct {n : ℕ} (gs : List (Equiv.Perm (Fin n))) :
    perms (gs.map (fun g => (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => decide (g i=j)).flatten)) =
      permsWord gs := by
  simp only [perms,permsWord,unary_length,List.length_map,flatten,List.append_assoc]

end RSGPaper.QuarticNumericOutput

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

theorem repeat_eq {A : Type} [Inhabited A] (fuel : Word) (count : ℕ) (v : A) (small : count ≤ fuel.length) :
    replicateBounded fuel count v = List.replicate count v := by
  rw [replicateBounded,boundedRange_eq fuel small]
  change (List.range count).map (Function.const ℕ v) = _
  rw [List.map_const,List.length_range]

private theorem vector_basis {t : ℕ} (i : Fin t) : vectorCode (basisDir i) = 2^i.val := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_two_pow]
  by_cases small : j<t
  · have value := number_testBit t (fun k => decide (basisDir i k=1)) ⟨j,small⟩
    change (vectorCode (basisDir i)).testBit j = _ at value
    rw [value]
    by_cases same : (⟨j,small⟩ : Fin t) = i
    · have eq : j=i.val := congrArg Fin.val same
      simp [same,basisDir,eq]
    · have unequal : j ≠ i.val := fun eq => same (Fin.ext eq)
      simp [basisDir,Pi.single_eq_of_ne same,unequal,Ne.symm unequal]
  · have smallCode : vectorCode (basisDir i) < 2^j :=
      (vectorCode_lt _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt small))
    have not : i.val ≠ j := by have := i.isLt; omega
    rw [Nat.testBit_lt_two_pow smallCode]
    simp [not]

theorem basis_correct (x : Config) (room : x.2.2 ≤ x.1.length) : basis x = basisCodes x.2.2 := by
  have width : (widthFuel x).length = x.2.2 := by simp [widthFuel,Nat.min_eq_left room]
  unfold basis basisCodes indices
  rw [width,← finRange_vals,List.map_map]
  simp only [Function.comp_def]
  apply List.map_congr_left
  intro i _
  have small : i.val ≤ (widthFuel x).length := by rw [width]; exact i.isLt.le
  rw [power_eq _ small,vector_basis]

theorem schedule_correct (x : Config) (room : x.2.2+2 ≤ x.1.length) :
    schedule x = (ColorRemovalPalette.pairs (List.finRange x.2.2)).map encodeStep := by
  have width : (widthFuel x).length = x.2.2 := by simp [widthFuel,Nat.min_eq_left (by omega : x.2.2 ≤ x.1.length)]
  unfold schedule indices ColorRemovalPalette.pairs
  rw [width,← finRange_vals,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  have small : i.val+3 ≤ x.1.length := by have := i.isLt; omega
  have bitWidth : i.val ≤ (widthFuel x).length := by rw [width]; exact i.isLt.le
  rw [List.map_replicate]
  simp only [Function.comp_def,repeat_eq _ _ _ small,power_eq _ bitWidth,encodeStep,vector_basis]

theorem bin_correct (x : Config) (i : ℕ) (room : x.2.2+2 ≤ x.1.length) (below : i+1 ≤ x.1.length) :
    bin x i = bins x.2.1 x.2.2 i := by
  unfold bin bins base baseLabels binLabels
  rw [repeat_eq _ _ _ below,basis_correct _ (by omega),schedule_correct _ room]

end RSGPaper.QuarticNumericPlanting

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticNumericCoordinates

open RSGRecognition
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticNumericProfile
open QuarticGraphSteps
open QuarticEffectiveChart
open ChartNumericInput
open EIGRawCoefficients
open EIGSiteChecks

theorem codeBit {n : ℕ} (v : Pos n) (i : Fin n) :
    (vectorCode v).testBit i.val = toBool (v i) := EIGNumericBits.number_testBit n (fun j => toBool (v j)) i

theorem codeBit_out {n : ℕ} (v : Pos n) {k : ℕ} (outside : n ≤ k) :
    (vectorCode v).testBit k = false :=
  Nat.testBit_lt_two_pow ((vectorCode_lt v).trans_le (Nat.pow_le_pow_right (by decide) outside))

theorem sliceBit (fuel : Word) {start n : ℕ} (hStart : start ≤ fuel.length) (hWidth : n ≤ fuel.length)
    (x : ℕ) (i : Fin n) :
    (slice fuel start n x).testBit i.val = x.testBit (start+i.val) := by
  rw [slice,cap_eq fuel hStart,cap_eq fuel hWidth,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp [i.isLt,Nat.add_comm]

theorem start_lt (w : ℕ) (i : Factor) : factorStart w (factorCode i) ≤ 14*w+2 := by
  rcases i with ⟨j,b⟩|b
  · have first : factorCode (.inl (j,b)) < 14 := by
      have h := j.isLt
      cases b <;> simp [factorCode,Bool.toNat] <;> omega
    simp only [factorStart,if_pos first]
    exact (Nat.mul_le_mul_right w first.le).trans (Nat.le_add_right _ _)
  · cases b <;> simp [factorCode,factorStart,Bool.toNat] <;> omega

theorem factor_width (w : ℕ) (i : Factor) : factorWidth w (factorCode i) = width (fun _ => w) i := by
  rcases i with ⟨j,b⟩|b
  · have first : factorCode (.inl (j,b)) < 14 := by
      have h := j.isLt
      cases b <;> simp [factorCode,Bool.toNat] <;> omega
    simp [factorWidth,first]
  · cases b <;> simp [factorWidth,factorCode,Bool.toNat]

theorem address_val (w : ℕ) (i : Factor) (j : Fin (width (fun _ => w) i)) :
    (addresses w ⟨i,j⟩).val = factorStart w (factorCode i)+j.val := by
  rcases i with ⟨a,b⟩|b
  · have first : factorCode (.inl (a,b)) < 14 := by
      have h := a.isLt
      cases b <;> simp [factorCode,Bool.toNat] <;> omega
    rw [factorStart,if_pos first]
    cases b
    · change j.val+w*(0+2*a.val) = (2*a.val+0)*w+j.val
      ring
    · change j.val+w*(1+2*a.val) = (2*a.val+1)*w+j.val
      ring
  · have zero : j.val=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
    cases b
    · change 14*w+0 = 14*w+(14-14)+j.val
      omega
    · change 14*w+1 = 14*w+(15-14)+j.val
      omega

theorem factor_read (fuel : Word) (w : ℕ) (room : 14*w+2 ≤ fuel.length)
    (v : (i : Factor) → Pos (width (fun _ => w) i)) (i : Factor) :
    factorValue fuel w (factorCode i) (vectorCode (flatten w v)) = vectorCode (v i) := by
  let n := width (fun _ => w) i
  have fit : n ≤ fuel.length := by
    have small : n ≤ 14*w+2 := by
      rcases i with i|i
      · change w ≤ 14*w+2
        omega
      · change 1 ≤ 14*w+2
        omega
    exact small.trans room
  unfold factorValue
  rw [factor_width]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · let j : Fin n := ⟨k,hk⟩
    change (slice fuel (factorStart w (factorCode i)) n (vectorCode (flatten w v))).testBit j.val = _
    rw [sliceBit fuel ((start_lt w i).trans room) fit,← address_val w i j,codeBit _ (addresses w ⟨i,j⟩),codeBit (v i) j]
    change toBool (flatten w v (addresses w ⟨i,j⟩)) = _
    have value := congrArg (fun q => v q.1 q.2) ((addresses w).symm_apply_apply ⟨i,j⟩)
    exact congrArg toBool value
  · have bound : slice fuel (factorStart w (factorCode i)) n (vectorCode (flatten w v)) < 2^n := by
      unfold slice
      rw [cap_eq _ fit]
      exact Nat.mod_lt _ (by positivity)
    rw [Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      codeBit_out (v i) (by omega : n ≤ k)]

theorem flatten_code_add (w : ℕ) (v z : (i : Factor) → Pos (width (fun _ => w) i)) :
    vectorCode (flatten w (v+z)) = (vectorCode (flatten w v) ^^^ vectorCode (flatten w z)) := by
  rw [flatten_add,vectorCode_add]

end RSGPaper.QuarticNumericCoordinates

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericChartCorrect

open RSGRecognition
open QuarticNumericChart
open QuarticNumericCoordinates
open QuarticVertexNumbers
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticUncoloredChart
open ChartNumericInput
open QuarticGraphSteps
open QuarticChannelLayout
open EIGSiteChecks

abbrev U (x : Shape) :=
  ColorRemovalGraph.Vertex (Vertex (fun _ => x.2.1) (fun _ => x.2.2.1)) (sideDim x)

def raw (x : Shape) (v : U x) : RawVertex :=
  (vectorCode (QuarticEffectiveChart.flatten x.2.1 v.1.1),
   vectorCode (QuarticEffectiveChart.flatten x.2.2.1 v.1.2),v.2.1,vectorCode v.2.2)

def Fits (x : Shape) : Prop := posDim x+1 ≤ x.1.length ∧ labDim x+sideDim x ≤ x.1.length

private theorem side_code (b : Bool) : vectorCode (sideWord b) = b.toNat := by cases b <;> decide

private theorem side_read {n : ℕ} (a : Pos n) (b : Bool) :
    (vectorCode ((splitCube n 1).symm (a,sideWord b))).testBit n = b := by
  let i := (0 : Fin 1).natAdd n
  have idx : i.val = n := by simp [i]
  have bits := codeBit ((splitCube n 1).symm (a,sideWord b)) i
  rw [idx] at bits
  rw [bits]
  have eq := congrArg (fun p : Pos n × Pos 1 => p.2 0)
    ((splitCube n 1).apply_symm_apply (a,sideWord b))
  change ((splitCube n 1).symm (a,sideWord b)) i = sideWord b 0 at eq
  rw [eq]
  cases b <;> decide

theorem unflatten_exact (x : Shape) (fits : Fits x) (v : U x) :
    unflatten x (vertexIndex (typed x) v).val = raw x v := by
  let a : Pos (posDim x) := QuarticEffectiveChart.flatten x.2.1 v.1.1
  let b : Lab (labDim x) := QuarticEffectiveChart.flatten x.2.2.1 v.1.2
  have hD : posDim x ≤ x.1.length := by have := fits.1; omega
  have hR : labDim x ≤ x.1.length := by have := fits.2; omega
  have hT : sideDim x ≤ x.1.length := by have := fits.2; omega
  have code := positionLabel x fits.2 v
  have p : position x (vertexIndex (typed x) v).val = vectorCode ((splitCube (posDim x) 1).symm (a,sideWord v.2.1)) := code.1
  have l : label x (vertexIndex (typed x) v).val = vectorCode ((splitCube (labDim x) (sideDim x)).symm (b,v.2.2)) := code.2
  rw [unflatten,p,l,slice_low _ hD,slice_low _ hR,slice_high _ hR hT,side_read a v.2.1]
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem flatten_exact (x : Shape) (fits : Fits x) (v : U x) :
    flatten x (raw x v) = (vertexIndex (typed x) v).val := by
  have hD : posDim x ≤ x.1.length := by have := fits.1; omega
  have hR : labDim x ≤ x.1.length := by have := fits.2; omega
  unfold flatten raw
  simp only
  have pCode := splice_correct x.1 hD (QuarticEffectiveChart.flatten x.2.1 v.1.1) (sideWord v.2.1)
  have lCode := splice_correct x.1 hR (QuarticEffectiveChart.flatten x.2.2.1 v.1.2) v.2.2
  rw [← side_code v.2.1]
  refine (congrArg₂ (splice x.1 (labDim x+sideDim x)) lCode pCode).trans ?_
  rw [splice,cap_eq _ fits.2,vertexIndex_read]
  exact Nat.add_comm _ _

end RSGPaper.QuarticNumericChartCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace RSGPaper.QuarticNumericPaletteCorrect

open RSGRecognition
open QuarticNumericPalette
open QuarticNumericProfile
open QuarticNumericCoordinates
open QuarticCompilerSizes
open QuarticGraphSteps
open QuarticEffectiveChart
open ChartNumericInput
open QuarticVertexNumbers
open QuarticGraphColors
open QuarticEffectivePalette
open EIGSiteChecks
open EIGNumericRuntime

theorem factor_range (i : Factor) : factorCode i < 16 := by
  rcases i with ⟨j,b⟩|b
  · have h := j.isLt
    cases b <;> simp [factorCode,Bool.toNat] <;> omega
  · cases b <;> decide

theorem factor_of_index (k : ℕ) (small : k < 16) : ∃ i : Factor, factorCode i=k := by
  by_cases main : k < 14
  · let j : Channel := ⟨k/2,by omega⟩
    by_cases b : k%2=0
    · exact ⟨.inl (j,false),by simp [factorCode,j,Bool.toNat]; omega⟩
    · exact ⟨.inl (j,true),by simp [factorCode,j,Bool.toNat]; omega⟩
  · have cases : k=14 ∨ k=15 := by omega
    rcases cases with rfl|rfl
    · exact ⟨.inr false,rfl⟩
    · exact ⟨.inr true,rfl⟩

def positionCode (d : ℕ) (p : Positions (fun _ => d)) : ℕ := vectorCode (flatten d p)
def labelCode (r : ℕ) (l : Labels (fun _ => r)) : ℕ := vectorCode (flatten r l)

theorem position_inj (d : ℕ) : Function.Injective (positionCode d) :=
  (vectorCode_injective _).comp (flatten d).injective

theorem label_inj (r : ℕ) : Function.Injective (labelCode r) :=
  (vectorCode_injective _).comp (flatten r).injective

theorem support_exact (x : Base) (fitP : posDim x ≤ x.1.length) (fitL : labDim x ≤ x.1.length)
    (p : Positions (fun _ => x.2.1)) (l : Labels (fun _ => x.2.2)) :
    support x (positionCode x.2.1 p) (labelCode x.2.2 l) = true ↔ ∀ i, p i=0 → l i=0 := by
  have test (i : Factor) :
      (!(decide (factorValue x.1 x.2.1 (factorCode i) (positionCode x.2.1 p)=0)) ||
        decide (factorValue x.1 x.2.2 (factorCode i) (labelCode x.2.2 l)=0)) = true ↔ p i=0 → l i=0 := by
    rw [positionCode,labelCode,factor_read _ _ fitP,factor_read _ _ fitL]
    simp [Bool.or_eq_true,QuarticEffectiveSteps.zero_code,imp_iff_not_or]
  rw [support,List.all_eq_true]
  constructor
  · intro h i
    exact (test i).mp (h _ (List.mem_range.mpr (factor_range i)))
  · intro h i hi
    obtain ⟨f,rfl⟩ := factor_of_index i (List.mem_range.mp hi)
    exact (test f).mpr (h f)

def keyCode (d : ℕ) (k : QuarticPalette.Key (fun _ => d)) : Key := (positionCode d k.1,k.2.map toBool)

theorem key_inj (d : ℕ) : Function.Injective (keyCode d) := by
  intro k l eq
  apply Prod.ext
  · exact position_inj d (congrArg Prod.fst eq)
  · exact List.map_injective_iff.mpr toBool_injective (congrArg Prod.snd eq)

def optionalCode (d : ℕ) : Option (QuarticPalette.Key (fun _ => d)) → OptionalKey
  | none => (false,0,[])
  | some k => (true,keyCode d k)

variable {x : Base}

def Encodes (R : Rules (fun _ => x.2.1) (fun _ => x.2.2))
    (s : QuarticGraphColors.Step (fun _ => x.2.1)) (b : QuarticNumericPalette.Step) : Prop :=
  b.1 = positionCode x.2.1 (position R s) ∧
    ∀ l : Labels (fun _ => x.2.2),
      evaluateRows (labelFuel x) (labelCode x.2.2 l) b.2 = (rows R s l).map toBool

theorem find_corresponds {A B : Type} {p : A → Bool} {q : B → Bool}
    {rel : A → B → Prop} {xs : List A} {ys : List B}
    (ws : List.Forall₂ rel xs ys) (test : ∀ a b, rel a b → p a=q b) :
    Option.Rel rel (xs.find? p) (ys.find? q) := by
  induction ws with
  | nil => exact .none
  | cons h hs ih =>
    simp only [List.find?_cons]
    rw [test _ _ h]
    split
    · exact .some h
    · exact ih

theorem lookup_exact (R : Rules (fun _ => x.2.1) (fun _ => x.2.2))
    (ts : List (QuarticGraphColors.Step (fun _ => x.2.1))) (ss : List QuarticNumericPalette.Step)
    (equiv : List.Forall₂ (Encodes (x := x) R) ts ss)
    (valid : ∀ t ∈ ts, Valid R t) (covers : ∀ t, Valid R t → t ∈ ts)
    (fitP : posDim x ≤ x.1.length) (fitL : labDim x ≤ x.1.length)
    (w : Vertex (fun _ => x.2.1) (fun _ => x.2.2)) :
    lookup x ss (positionCode x.2.1 w.1,labelCode x.2.2 w.2) = optionalCode x.2.1 (QuarticPalette.rawColor R w) := by
  let ok : QuarticGraphColors.Step (fun _ => x.2.1) → Bool :=
    fun t => decide (positionCode x.2.1 (position R t) = positionCode x.2.1 w.1)
  let hit : QuarticNumericPalette.Step → Bool := fun s => decide (s.1=positionCode x.2.1 w.1)
  have selected := find_corresponds equiv (p := ok) (q := hit) (fun t s h => by simp [ok,hit,h.1])
  have indexed : ss[stepIndex ss (positionCode x.2.1 w.1)]? = ss.find? hit := (List.find?_eq_getElem?_findIdx).symm
  by_cases supportSet : ∀ i, w.1 i=0 → w.2 i=0
  · have supportTrue := (support_exact x fitP fitL w.1 w.2).mpr supportSet
    cases found : ts.find? ok <;> cases foundB : ss.find? hit <;> rw [found,foundB] at selected
    · have missingIndex : ¬ stepIndex ss (positionCode x.2.1 w.1) < ss.length := by
        intro existsIndex
        rw [List.getElem?_eq_getElem existsIndex,foundB] at indexed
        contradiction
      have absent : QuarticPalette.rawColor R w = none := by
        by_contra ne
        obtain ⟨t,h⟩ := (QuarticPalette.raw_exists _ _).mp ne
        exact List.find?_eq_none.mp found t (covers t h.1) (by simp [ok,h.2.1])
      simp [lookup,missingIndex,absent,optionalCode]
    · cases selected
    · cases selected
    · rename_i t b
      cases selected with
      | some h =>
        have inBounds : stepIndex ss (positionCode x.2.1 w.1) < ss.length := by
          by_contra out
          rw [List.getElem?_eq_none (Nat.le_of_not_gt out),foundB] at indexed
          contradiction
        have test : ok t = true := List.find?_some found
        have hp : position R t = w.1 :=
          position_inj x.2.1 (of_decide_eq_true test)
        have supports : Supported R t w.2 := by
          unfold Supported
          rw [hp]
          exact supportSet
        have actual := QuarticPalette.raw_at R w t ⟨valid t (List.mem_of_find?_eq_some found),hp,supports⟩
        simp only [lookup,Prod.fst,Prod.snd,if_pos inBounds,supportTrue,if_true,indexed,foundB,Option.getD_some,
          actual,optionalCode,keyCode]
        exact congrArg (fun values => (true,positionCode x.2.1 w.1,values)) (h.2 w.2)
  · have supportFalse : support x (positionCode x.2.1 w.1) (labelCode x.2.2 w.2) = false := by
      apply Bool.eq_false_iff.mpr
      exact fun yes => supportSet ((support_exact x fitP fitL w.1 w.2).mp yes)
    have absent : QuarticPalette.rawColor R w = none := by
      by_contra ne
      obtain ⟨t,_,p,conditions⟩ := (QuarticPalette.raw_exists _ _).mp ne
      exact supportSet (by simpa [Supported,p] using conditions)
    rw [absent]
    simp [lookup,supportFalse,optionalCode]

theorem decode_exact (b : Base) (room : labDim b ≤ b.1.length)
    (w : Vertex (fun _ => b.2.1) (fun _ => b.2.2)) :
    decode b (vertexIndex (QuarticEffectiveChart.chart b.2.1 b.2.2) w).val =
      (positionCode b.2.1 w.1,labelCode b.2.2 w.2) := by
  let C := QuarticEffectiveChart.chart b.2.1 b.2.2
  have bound : labelCode b.2.2 w.2 < 2^labDim b := vectorCode_lt _
  have range : (vertexIndex C w).val =
      labelCode b.2.2 w.2 + 2^labDim b*positionCode b.2.1 w.1 := vertexIndex_read C w
  rw [decode,range,cap_eq _ room,Nat.add_comm (labelCode b.2.2 w.2),Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt bound,add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt bound]

theorem eraseDups_map_injective {A B : Type} [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B]
    (f : A → B) (one : Function.Injective f) (xs : List A) :
    (xs.map f).eraseDups = xs.eraseDups.map f := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    rw [List.map_cons,List.eraseDups_cons,List.eraseDups_cons,List.map_cons,List.filter_map]
    have tests : (fun b => !(f b == f a)) = (fun b => !(b == a)) := by
      funext b
      congr 1
      exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans (one.eq_iff.trans beq_iff_eq.symm))
    simp only [Function.comp_def]
    rw [tests,eraseDups_map_injective f one]
termination_by xs.length
decreasing_by exact lt_of_le_of_lt (List.length_filter_le _ xs) (Nat.lt_succ_self _)

private theorem present_map (d : ℕ) (xs : List (Option (QuarticPalette.Key (fun _ => d)))) :
    presentKeys (xs.map (optionalCode d)) = (xs.filterMap id).map (keyCode d) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp [presentKeys,optionalCode] at ih ⊢ <;> rw [ih]

theorem keys_exact (R : Rules (fun _ => x.2.1) (fun _ => x.2.2))
    (ts : List (QuarticGraphColors.Step (fun _ => x.2.1))) (ss : List QuarticNumericPalette.Step)
    (equiv : List.Forall₂ (Encodes (x := x) R) ts ss)
    (valid : ∀ t ∈ ts, Valid R t) (covers : ∀ t, Valid R t → t ∈ ts)
    (room : 2^(posDim x+labDim x) ≤ x.1.length) :
    QuarticNumericPalette.keys x ss =
      (QuarticEffectivePalette.keys (QuarticVertexNumbers.vertices (QuarticEffectiveChart.chart x.2.1 x.2.2))
        (QuarticPalette.rawColor R)).map (keyCode x.2.1) := by
  let C := QuarticEffectiveChart.chart x.2.1 x.2.2
  have dim : posDim x+labDim x ≤ x.1.length := Nat.lt_two_pow_self.le.trans room
  have p : posDim x ≤ x.1.length := (Nat.le_add_right _ _).trans dim
  have l : labDim x ≤ x.1.length := (Nat.le_add_left _ _).trans dim
  have read (i : Fin (2^(C.d+C.r))) :
      lookup x ss (decode x i.val) = optionalCode x.2.1 (QuarticPalette.rawColor R ((vertexIndex C).symm i)) := by
    let w := (vertexIndex C).symm i
    have num : vertexIndex C w = i := (vertexIndex C).apply_symm_apply i
    rw [← num,decode_exact _ l,Equiv.symm_apply_apply]
    exact lookup_exact R ts ss equiv valid covers p l w
  unfold QuarticNumericPalette.keys computedKeys QuarticNumericPalette.vertices QuarticEffectivePalette.keys
  rw [cap_eq _ dim,boundedRange_eq _ room,MatrixBits.ofFn_map_range]
  have rawList : (List.ofFn fun i : Fin (2^(C.d+C.r)) => lookup x ss (decode x i.val)) =
      ((QuarticVertexNumbers.vertices C).map (QuarticPalette.rawColor R)).map (optionalCode x.2.1) := by
    rw [QuarticVertexNumbers.vertices,List.map_ofFn,List.map_ofFn]
    exact congrArg List.ofFn (funext read)
  change QuarticNumericLists.dedup (presentKeys (List.ofFn fun i : Fin (2^(C.d+C.r)) => lookup x ss (decode x i.val))) = _
  rw [rawList]
  rw [present_map,QuarticNumericLists.dedup_correct,eraseDups_map_injective _ (key_inj x.2.1)]
  congr 2
  simp only [List.filterMap_map,Function.id_comp]
  rfl

def indexCode {n : ℕ} : Option (Fin n) → Bool × ℕ
  | none => (false,0)
  | some j => (true,j.val)

theorem class_exact (d : ℕ) (classes : List (QuarticPalette.Key (fun _ => d)))
    (raw : Option (QuarticPalette.Key (fun _ => d)))
    (present : ∀ k, raw=some k → k ∈ classes) :
    classNumber (classes.map (keyCode d)) (optionalCode d raw) =
      indexCode (raw.bind (locate classes)) := by
  cases raw with
  | none => rfl
  | some k =>
    have pred : keyEq (keyCode d k) ∘ keyCode d = (fun q => q == k) := by
      funext q
      apply Bool.eq_iff_iff.mpr
      rw [Function.comp_apply,keyEq_correct,(key_inj d).eq_iff,beq_iff_eq,eq_comm]
    have fit := List.idxOf_lt_length_of_mem (present k rfl)
    simp only [classNumber,optionalCode,Prod.fst,Prod.snd,if_true,List.findIdx_map,pred,List.length_map,
      Option.bind_some,locate,dif_pos fit,indexCode]
    change (decide (classes.idxOf k < classes.length),classes.idxOf k) = _
    simp [fit]

end RSGPaper.QuarticNumericPaletteCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace RSGPaper.QuarticNumericAdjacencyCorrect

open RSGRecognition
open QuarticNumericEmit
open QuarticNumericChartCorrect
open QuarticNumericChart
open QuarticNumericCoordinates
open QuarticNumericPaletteCorrect
open QuarticVertexNumbers
open ChartNumericInput
open QuarticGraphSteps
open ColorRemovalGraph

private theorem contains_test (a : ℕ) (xs : List ℕ) :
    (!ColorRemovalNumeric.absent a xs) = xs.contains a := by
  have no : ColorRemovalNumeric.absent a xs = true ↔ a ∉ xs := by
    unfold ColorRemovalNumeric.absent
    simp only [List.all_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
    exact ⟨fun h mem => h a mem rfl,fun h z mem eq => h (eq ▸ mem)⟩
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',List.contains_iff_mem]
  cases h : ColorRemovalNumeric.absent a xs <;> simp [h] at no ⊢ <;> exact no

variable {x : Coloring} {c : ℕ}

abbrev BaseVertex (x : Coloring) :=
  QuarticGraphSteps.Vertex (fun _ => x.1.2.1) (fun _ => x.1.2.2.1)

def difference (x : Coloring) (u v : BaseVertex x) : ℕ × ℕ :=
  (positionCode x.1.2.1 (u.1+v.1),labelCode x.1.2.2.1 (u.2+v.2))

def CorrectClasses (x : Coloring) (B : Palette (BaseVertex x) c) : Prop :=
  ∀ u v : BaseVertex x, color x (difference x u v).1 (difference x u v).2 = indexCode (B.color u v)

theorem adjacent_exact (B : Palette (BaseVertex x) c) (classifies : CorrectClasses x B)
    (bins : Fin c → List ℕ) (readBin : ∀ i : Fin c, QuarticNumericPlanting.bin x.2.1 i.val = bins i)
    (u v : QuarticNumericChartCorrect.U x.1) :
    QuarticNumericEmit.adjacent x (raw x.1 u) (raw x.1 v) =
      ColorRemovalWordPlan.adjacent B (fun a b => decide (a=b)) bins u v := by
  have hp : ((raw x.1 u).1 ^^^ (raw x.1 v).1) = (difference x u.1 v.1).1 := by
    unfold raw difference positionCode
    exact (flatten_code_add _ _ _).symm
  have hl : ((raw x.1 u).2.1 ^^^ (raw x.1 v).2.1) = (difference x u.1 v.1).2 := by
    unfold raw difference labelCode
    exact (flatten_code_add _ _ _).symm
  have hf : ((raw x.1 u).2.2.2 ^^^ (raw x.1 v).2.2.2) = vectorCode (u.2.2+v.2.2) :=
    (vectorCode_add _ _).symm
  have baseSame :
      (decide ((raw x.1 u).1=(raw x.1 v).1) && decide ((raw x.1 u).2.1=(raw x.1 v).2.1)) =
        decide (u.1=v.1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    change (positionCode x.1.2.1 u.1.1 = positionCode x.1.2.1 v.1.1 ∧
      labelCode x.1.2.2.1 u.1.2 = labelCode x.1.2.2.1 v.1.2) ↔ u.1=v.1
    rw [(position_inj _).eq_iff,(label_inj _).eq_iff]
    exact Prod.ext_iff.symm
  have link : linked x (raw x.1 u) (raw x.1 v) = (B.color u.1 v.1).any
      (fun i => (bins i).contains (vectorCode (u.2.2+v.2.2))) := by
    unfold linked
    rw [hp,hl,classifies u.1 v.1,hf]
    cases h : B.color u.1 v.1 with
    | none => rfl
    | some i =>
      change (!ColorRemovalNumeric.absent (vectorCode (u.2.2+v.2.2)) (QuarticNumericPlanting.bin x.2.1 i.val)) = _
      rw [readBin]
      exact contains_test _ _
  unfold QuarticNumericEmit.adjacent ColorRemovalWordPlan.adjacent
  rw [baseSame,link]
  have same (a b : Bool) : (a == b) = decide (a=b) := by cases a <;> cases b <;> decide
  have different (a b : Bool) : (!(a == b)) = decide (a≠b) := by cases a <;> cases b <;> decide
  change (decide (u.1=v.1) && !(u.2.1 == v.2.1) || (u.2.1 == v.2.1) && _) = _
  rw [different,same]

theorem adjacency_exact (fits : Fits x.1) (B : Palette (BaseVertex x) c) (classifies : CorrectClasses x B)
    (bins : Fin c → List ℕ) (readBin : ∀ i : Fin c, QuarticNumericPlanting.bin x.2.1 i.val = bins i)
    (u v : QuarticNumericChartCorrect.U x.1) :
    adjacency x (vertexIndex (typed x.1) u).val (vertexIndex (typed x.1) v).val =
      ColorRemovalWordPlan.adjacent B (fun a b => decide (a=b)) bins u v := by
  rw [adjacency,unflatten_exact _ fits,unflatten_exact _ fits]
  exact adjacent_exact B classifies bins readBin u v

end RSGPaper.QuarticNumericAdjacencyCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace RSGPaper.QuarticNumericEmitCorrect

open RSGRecognition
open QuarticNumericChart
open QuarticNumericGenerators
open QuarticNumericEmit
open QuarticNumericOutput
open QuarticVertexNumbers

theorem range_map_ofFn {A : Type} {n : ℕ} (f : ℕ → A) (g : Fin n → A)
    (point : ∀ i : Fin n, f i.val = g i) :
    (List.range n).map f = List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have small : i < n := by simpa using hi'
    simpa only [List.getElem_map,List.getElem_range,List.getElem_ofFn] using point ⟨i,small⟩

abbrev count (x : Shape) := 2^((typed x).d+(typed x).r)

def HasRoom (x : Shape) : Prop := count x ≤ x.1.length

private theorem posFits (x : Shape) (room : HasRoom x) : posDim x+1 ≤ x.1.length :=
  (Nat.le_add_right _ _).trans ((Nat.lt_two_pow_self (n := (typed x).d+(typed x).r)).le.trans room)

private theorem labFits (x : Shape) (room : HasRoom x) : labDim x+sideDim x ≤ x.1.length :=
  (Nat.le_add_left _ _).trans ((Nat.lt_two_pow_self (n := (typed x).d+(typed x).r)).le.trans room)

theorem codes_exact (x : Shape) (room : HasRoom x) : codes x = List.range (count x) := by
  change 2^((posDim x+1)+(labDim x+sideDim x)) ≤ _ at room
  have same : (posDim x+1)+(labDim x+sideDim x) = posDim x+1+labDim x+sideDim x := by omega
  rw [same] at room
  rw [codeList x room,← same]
  rfl

theorem chart_exact (x : Shape) (room : HasRoom x) :
    chartBytes x = chartWord (QuarticVertexNumbers.chart (typed x)) := by
  unfold chartBytes
  rw [codes_exact x room,range_map_ofFn _ _ (chart_row x (posFits x room) (labFits x room))]
  apply QuarticNumericOutput.chart_correct
  · rw [List.length_take,Nat.min_eq_left (posFits x room)]
    rfl
  · rw [List.length_take,Nat.min_eq_left (labFits x room)]
    rfl

theorem graph_exact (x : Coloring) (room : HasRoom x.1) (G : SimpleGraph (Fin (count x.1)))
    (adj : DecidableRel G.Adj) (edge : ∀ i j : Fin (count x.1),
      adjacency x i.val j.val = @decide (G.Adj i j) (adj i j)) :
    QuarticNumericOutput.graph (graphRows x) = graphWord G adj := by
  unfold graphRows
  rw [codes_exact x.1 room]
  have rows : (List.range (count x.1)).map (fun i => (List.range (count x.1)).map (adjacency x i)) =
      List.ofFn (fun i : Fin (count x.1) => List.ofFn fun j : Fin (count x.1) => @decide (G.Adj i j) (adj i j)) :=
    range_map_ofFn _ _ (fun i => range_map_ofFn _ _ (edge i))
  rw [rows,QuarticNumericOutput.graph_correct]

theorem generator_exact (x : Shape) (room : HasRoom x) (g : Generator) (p : Equiv.Perm (Fin (count x)))
    (exactImage : ∀ i : Fin (count x), image x g i.val = (p i).val) :
    generatorBytes x g = (List.ofFn fun i : Fin (count x) => List.ofFn fun j : Fin (count x) => decide (p i=j)).flatten := by
  unfold generatorBytes
  rw [codes_exact x room]
  congr 1
  apply range_map_ofFn
  intro i
  apply range_map_ofFn
  intro j
  rw [matrixEntry,exactImage i]
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,Fin.val_inj])

theorem certificate_exact (x : Shape) (room : HasRoom x) (gs : List Generator)
    (ps : List (Equiv.Perm (Fin (count x))))
    (images : List.Forall₂ (fun g p => ∀ i : Fin (count x), image x g i.val = (p i).val) gs ps) :
    certificate x gs = permsWord ps := by
  unfold certificate
  have tables : gs.map (generatorBytes x) =
      ps.map (fun p => (List.ofFn fun i : Fin (count x) => List.ofFn fun j : Fin (count x) => decide (p i=j)).flatten) := by
    induction images with
    | nil => rfl
    | cons step rest ih =>
      simp only [List.map_cons]
      rw [generator_exact x room _ _ step,ih]
  rw [tables,QuarticNumericOutput.perms_correct]

theorem output_exact (x : Coloring) (room : HasRoom x.1) (g : SimpleGraph (Fin (count x.1)))
    (adj : DecidableRel g.Adj) (gs : List Generator) (ps : List (Equiv.Perm (Fin (count x.1))))
    (edges : ∀ i j : Fin (count x.1), adjacency x i.val j.val = @decide (g.Adj i j) (adj i j))
    (images : List.Forall₂ (fun u p => ∀ i : Fin (count x.1), image x.1 u i.val = (p i).val) gs ps) :
    encode x gs = chartInstanceWord g adj (QuarticVertexNumbers.chart (typed x.1)) ++ permsWord ps := by
  rw [encode,wire,graph_exact x room g adj edges,chart_exact x.1 room,certificate_exact x.1 room _ _ images]
  rfl

end RSGPaper.QuarticNumericEmitCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericKernelAddress

open RSGRecognition
open QuarticNumericKernel
open QuarticNumericCoordinates
open QuarticNumericProfile
open QuarticNumericPalette
open QuarticGraphSteps
open QuarticEffectiveChart
open QuarticCompilerSizes
open QuarticProfileMatrix
open ChartNumericInput

theorem factor_for_pos (r : ℕ) (hr : 0 < r) (i : Factor) (k : Fin (width (fun _ => r) i)) :
    factorFor r (addresses r ⟨i,k⟩).val = factorCode i ∧
    coordinateFor r (addresses r ⟨i,k⟩).val = k.val := by
  rw [address_val]
  rcases i with ⟨j,b⟩|b
  · have lower : factorCode (.inl (j,b)) < 14 := by
      have h := j.isLt
      cases b <;> simp [factorCode,Bool.toNat] <;> omega
    have index : k.val < r := k.isLt
    have atMost := Nat.mul_le_mul_right r (show factorCode (.inl (j,b))+1 ≤ 14 from lower)
    rw [Nat.add_mul,one_mul] at atMost
    have inside : factorCode (.inl (j,b))*r+k.val < 14*r := by omega
    rw [factorStart,if_pos lower,factorFor,if_pos inside,coordinateFor,if_pos inside,
      Nat.mul_comm (factorCode (.inl (j,b))),Nat.mul_add_div hr,Nat.div_eq_of_lt index,add_zero,
      Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt index]
    exact ⟨rfl,rfl⟩
  · have zero : k.val=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)
    cases b <;> simp [factorFor,coordinateFor,factorStart,factorCode,zero,Bool.toNat] <;> omega

theorem matrix_address (b : Base) (fit : posDim b ≤ b.1.length) (positive : 0 < b.2.2)
    (p : Positions (fun _ => b.2.1)) (i : Factor) (k : Fin (width (fun _ => b.2.2) i)) :
    matrixAddress b (vectorCode (flatten b.2.1 p)) (addresses b.2.2 ⟨i,k⟩).val =
      (codedAddresses b.2.1 b.2.2 ⟨i,p i,k⟩).val := by
  obtain ⟨first,last⟩ := factor_for_pos b.2.2 positive i k
  rw [matrixAddress,first,last,factor_read _ _ fit]
  exact tableAddress_correct _ _ _ (by unfold posDim at fit; omega) _ _ _

end RSGPaper.QuarticNumericKernelAddress

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

namespace RSGPaper.QuarticNumericKernelCorrect

open RSGRecognition
open QuarticNumericKernel
open QuarticNumericCoordinates
open QuarticNumericKernelAddress
open QuarticGraphSteps
open QuarticGraphColors
open QuarticProfileKernel
open QuarticProfileMatrix
open QuarticNumericPalette
open QuarticCompilerSizes
open QuarticEffectiveChart
open ChartNumericInput
open EIGSiteChecks

def addressesOf (b : Base) (fuel : Word) (width : fuel.length = tableWidth b.2.1 b.2.2) :
    Address (fun _ => b.2.1) (fun _ => b.2.2) ≃ Fin fuel.length :=
  (codedAddresses b.2.1 b.2.2).trans (finCongr width.symm)

private theorem basis_bit {n : ℕ} (i j : Fin n) :
    (toBool (EIGLinearSystem.basis i j)) = decide (j.val=i.val) := by
  by_cases h : j=i
  · subst j
    simp [EIGLinearSystem.basis,EIGSiteChecks.toBool]
  · have ne : j.val≠i.val := fun eq => h (Fin.ext eq)
    simp [EIGLinearSystem.basis,Pi.single_eq_of_ne h,EIGSiteChecks.toBool,ne]

theorem coefficient_exact (b : Base) (fit : posDim b ≤ b.1.length) (positive : 0 < b.2.2)
    (fuel : Word) (width : fuel.length = tableWidth b.2.1 b.2.2) (p q : Positions (fun _ => b.2.1))
    (mask : ℕ) (k : Fin fuel.length) (j : Fin (labDim b)) :
    contribution b (positionCode b p) (positionCode b q) mask k.val j.val =
      ((labelCode b (labelDifference p (p+q)
        ((table (addressesOf b fuel width)).symm (EIGLinearSystem.basis k)))).testBit j.val && mask.testBit j.val) := by
  let i := (addresses b.2.2).symm j
  have idx : (addresses b.2.2) i = j := (addresses b.2.2).apply_symm_apply j
  rw [← idx]
  have add : (positionCode b p ^^^ positionCode b q) = positionCode b (p+q) :=
    (flatten_code_add _ _ _).symm
  unfold contribution
  rw [add]
  unfold positionCode
  rw [matrix_address b fit positive p i.1 i.2,matrix_address b fit positive (p+q) i.1 i.2]
  unfold labelCode
  rw [codeBit]
  let delta := labelDifference p (p+q) ((table (addressesOf b fuel width)).symm (EIGLinearSystem.basis k))
  have read := congrArg (fun a => delta a.1 a.2) ((addresses b.2.2).symm_apply_apply i)
  change flatten b.2.2 delta (addresses b.2.2 i) = delta i.1 i.2 at read
  rw [read]
  change (mask.testBit (addresses b.2.2 i).val &&
      (decide ((codedAddresses b.2.1 b.2.2 ⟨i.1,p i.1,i.2⟩).val=k.val) ^^
       decide ((codedAddresses b.2.1 b.2.2 ⟨i.1,(p+q) i.1,i.2⟩).val=k.val))) =
    (toBool (EIGLinearSystem.basis k (addressesOf b fuel width ⟨i.1,p i.1,i.2⟩)+
      EIGLinearSystem.basis k (addressesOf b fuel width ⟨i.1,(p+q) i.1,i.2⟩)) && mask.testBit (addresses b.2.2 i).val)
  rw [EIGLinearSystem.toBool_add,basis_bit,basis_bit,Bool.and_comm]
  rfl

theorem row_exact (b : Base) (fitP : posDim b ≤ b.1.length) (fitL : labDim b ≤ b.1.length)
    (positive : 0 < b.2.2) (fuel : Word) (width : fuel.length = tableWidth b.2.1 b.2.2)
    (R : Rules (fun _ => b.2.1) (fun _ => b.2.2)) (s : QuarticGraphColors.Step (fun _ => b.2.1))
    (p : Positions (fun _ => b.2.1)) (m : ℕ) (ℓ : Labels (fun _ => b.2.2) →ₗ[Bit] Bit)
    (codes : Mask b m ℓ) :
    row b fuel (positionCode b p) (positionCode b (position R s)) m =
      EIGLinearSystem.row (equation (addressesOf b fuel width) R s p ℓ) := by
  unfold row EIGLinearSystem.row
  apply Prod.ext
  · change (List.range fuel.length).map _ = List.ofFn _
    rw [QuarticNumericField.index_map]
    apply congrArg List.ofFn
    funext k
    let δ := labelDifference p (p+position R s) ((table (addressesOf b fuel width)).symm (EIGLinearSystem.basis k))
    change entry b (positionCode b p) (positionCode b (position R s)) m k.val = toBool (ℓ δ)
    rw [← codes δ]
    unfold entry QuarticNumericPalette.dot
    congr 1
    apply List.map_congr_left
    intro j inside
    have hj : j < labDim b := by
      have h := List.mem_range.mp inside
      rwa [QuarticNumericPalette.labelFuel,List.length_take,Nat.min_eq_left fitL] at h
    exact coefficient_exact b fitP positive fuel width p (position R s) m k ⟨j,hj⟩
  · rfl

theorem positions_exact (b : Base) (room : 2^(posDim b) ≤ b.1.length) :
    QuarticNumericKernel.positions b = (QuarticEffectiveSteps.positions b.2.1).map (positionCode b) := by
  have fit : posDim b ≤ b.1.length := Nat.lt_two_pow_self.le.trans room
  unfold QuarticNumericKernel.positions QuarticEffectiveSteps.positions QuarticEffectiveSteps.cubes
  rw [cap_eq _ fit,EIGNumericRuntime.boundedRange_eq _ room,List.map_map,List.map_ofFn,
    ← EIGNumericRuntime.finRange_vals,List.finRange,List.map_ofFn]
  congr 1
  funext i
  unfold positionCode
  simp only [Function.comp_def,Equiv.apply_symm_apply]
  exact (QuarticVertexNumbers.bitsAt_correct i).symm

private theorem rows_zip {A B C : Type} {p : A → B → Prop} {f : A → C} {g : B → C}
    {as : List A} {bs : List B} (paired : List.Forall₂ p as bs) (point : ∀ a b, p a b → f a = g b) :
    as.map f = bs.map g := by
  induction paired with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,point _ _ h,ih]

theorem matrix_exact (b : Base) (room : 2^(posDim b) ≤ b.1.length) (fits : labDim b ≤ b.1.length)
    (positive : 0 < b.2.2) (fuel : Word) (width : fuel.length = tableWidth b.2.1 b.2.2)
    (R : Rules (fun _ => b.2.1) (fun _ => b.2.2))
    (ts : List (QuarticGraphColors.Step (fun _ => b.2.1))) (ss : List QuarticNumericPalette.Step)
    (correct : List.Forall₂ (StepMask b R) ts ss) :
    matrix b fuel ss =
      (equations (addressesOf b fuel width) R ts (QuarticEffectiveSteps.positions b.2.1)).map EIGLinearSystem.row := by
  have fitP : posDim b ≤ b.1.length := Nat.lt_two_pow_self.le.trans room
  unfold matrix equations
  rw [List.map_flatMap,positions_exact _ room]
  induction correct with
  | nil => rfl
  | cons h rest ih =>
    simp only [List.flatMap_cons]
    rw [ih]
    congr 1
    rw [List.flatMap_map,List.map_flatMap]
    apply List.flatMap_congr
    intro p _
    rw [List.map_map,h.1]
    apply rows_zip h.2
    intro mask ℓ agrees
    exact row_exact b fitP fits positive fuel width R _ p mask ℓ agrees

end RSGPaper.QuarticNumericKernelCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace RSGPaper.QuarticNumericGeneratorCorrect

open RSGRecognition
open QuarticNumericChart
open QuarticNumericChartCorrect
open QuarticNumericCoordinates
open QuarticNumericGenerators
open QuarticNumericKernelAddress
open ChartNumericInput
open QuarticVertexNumbers
open QuarticGraphSteps
open QuarticProfileMatrix
open QuarticRootAction
open QuarticProfileKernel
open ColorRemovalGroup
open ColorRemovalAction
open EIGSiteChecks

def wireProfile (x : Shape) (w : Word) : Profiles (fun _ => x.2.1) (fun _ => x.2.2.1) :=
  (table (codedAddresses x.2.1 x.2.2.1)).symm (QuarticGeneratorEmit.unpack w)

theorem profile_exact (x : Shape) (fits : Fits x) (positive : 0 < x.2.2.1) (w : Word)
    (p : Positions (fun _ => x.2.1)) :
    profileAt x (vectorCode (QuarticEffectiveChart.flatten x.2.1 p)) w =
      vectorCode (QuarticEffectiveChart.flatten x.2.2.1 (fun i => wireProfile x w i (p i))) := by
  have fitP : QuarticNumericPalette.posDim (base x) ≤ x.1.length := by
    change posDim x ≤ _
    have := fits.1
    omega
  have fitL : QuarticNumericPalette.labDim (base x) ≤ (base x).1.length := by
    change labDim x ≤ x.1.length
    have := fits.2
    omega
  unfold profileAt QuarticNumericPalette.labelFuel
  have nEq : QuarticNumericPalette.labDim (base x) = 14*x.2.2.1+2 := rfl
  rw [List.length_take,Nat.min_eq_left fitL,nEq,QuarticNumericField.index_map,QuarticNumericField.pack_list]
  unfold QuarticNumericField.pack vectorCode
  congr 1
  funext j
  let a := (QuarticEffectiveChart.addresses x.2.2.1).symm j
  have actual : QuarticEffectiveChart.addresses x.2.2.1 a = j :=
    (QuarticEffectiveChart.addresses x.2.2.1).apply_symm_apply j
  rw [← actual]
  change (w[QuarticNumericKernel.matrixAddress (base x) (vectorCode (QuarticEffectiveChart.flatten (base x).2.1 p))
    (QuarticEffectiveChart.addresses (base x).2.2 ⟨a.1,a.2⟩).val]?.getD false) = _
  rw [matrix_address (base x) fitP positive p a.1 a.2]
  change (w[(codedAddresses x.2.1 x.2.2.1 ⟨a.1,p a.1,a.2⟩).val]?.getD false) =
    toBool (QuarticEffectiveChart.flatten x.2.2.1 (fun i => wireProfile x w i (p i))
      (QuarticEffectiveChart.addresses x.2.2.1 a))
  have reads := congrArg (fun b => wireProfile x w b.1 (p b.1) b.2)
    ((QuarticEffectiveChart.addresses x.2.2.1).symm_apply_apply a)
  rw [show (QuarticEffectiveChart.flatten x.2.2.1 (fun i => wireProfile x w i (p i))
      (QuarticEffectiveChart.addresses x.2.2.1 a)) = wireProfile x w a.1 (p a.1) a.2 from reads]
  change _ = EIGSiteChecks.toBool (EIGSiteChecks.fromBool (w[(codedAddresses x.2.1 x.2.2.1
    ⟨a.1,p a.1,a.2⟩).val]?.getD false))
  rw [toBool_fromBool]

def shiftWord (x : Shape) (p : Positions (fun _ => x.2.1)) : Generator :=
  (0,vectorCode (QuarticEffectiveChart.flatten x.2.1 p),0,[])

def profileWord (w : Word) : Generator := (1,0,0,w)

def sidesWord (x : Shape) (s : SideAction (sideDim x)) : Generator :=
  (if s.swap then 3 else 2,vectorCode (s.offset false),vectorCode (s.offset true),[])

def Realizes (x : Shape) (g : Generator) (p : Equiv.Perm (U x)) : Prop :=
  ∀ v : U x, move x g (raw x v) = raw x (p v)

theorem realizes_shift (x : Shape) (p : Positions (fun _ => x.2.1)) :
    Realizes x (shiftWord x p) (QuarticLiftGenerators.lift (QuarticGenerators.positionTranslation p)) := by
  intro v
  have shift (q : Positions (fun _ => x.2.1)) :
      (vectorCode (QuarticEffectiveChart.flatten x.2.1 q) ^^^ vectorCode (QuarticEffectiveChart.flatten x.2.1 p)) =
        vectorCode (QuarticEffectiveChart.flatten x.2.1 (p+q)) := by
    rw [flatten_code_add,Nat.xor_comm]
  have exactValue : QuarticLiftGenerators.lift (QuarticGenerators.positionTranslation p) v =
      ((p+v.1.1,v.1.2),v.2) := by
    change (((p+v.1.1,0+v.1.2),v.2.1 ^^ false,v.2.2+0)) = _
    simp
  rw [exactValue]
  simp [move,shiftWord,raw,shift]

theorem realizes_profile (x : Shape) (fits : Fits x) (positive : 0 < x.2.2.1) (w : Word) :
    Realizes x (profileWord w) (QuarticLiftGenerators.lift (pureAut (wireProfile x w))) := by
  intro v
  have exactValue : QuarticLiftGenerators.lift (pureAut (wireProfile x w)) v =
      ((v.1.1,v.1.2+(fun i => wireProfile x w i (v.1.1 i))),v.2) := by
    change ((v.1.1,v.1.2+(fun i => wireProfile x w i (v.1.1 i))),v.2.1 ^^ false,v.2.2+0) = _
    simp
  rw [exactValue]
  simp only [move,profileWord,raw,Nat.one_ne_zero,if_false,if_true]
  rw [profile_exact x fits positive,flatten_code_add]

theorem realizes_sides (x : Shape) (s : SideAction (sideDim x)) :
    Realizes x (sidesWord x s) (s.on 1) := by
  intro v
  have last : (s.on (1 : Equiv.Perm (Vertex (fun _ => x.2.1) (fun _ => x.2.2.1))) v) = (v.1,v.2.1 ^^ s.swap,v.2.2+s.offset v.2.1) := rfl
  rw [last]
  rcases s with ⟨swap,offset⟩
  rcases v with ⟨u,side,z⟩
  cases swap <;> cases side <;> simp [move,sidesWord,raw,vectorCode_add]

theorem image_exact (x : Shape) (fits : Fits x) (g : Generator) (p : Equiv.Perm (U x))
    (acts : Realizes x g p) (i : Fin (2^((typed x).d+(typed x).r))) :
    image x g i.val = (((vertexIndex (typed x)).permCongr p) i).val := by
  let v := (vertexIndex (typed x)).symm i
  have e : vertexIndex (typed x) v = i := (vertexIndex (typed x)).apply_symm_apply i
  rw [← e,image,unflatten_exact x fits,acts,flatten_exact x fits]
  change (vertexIndex (typed x) (p v)).val = (vertexIndex (typed x) (p ((vertexIndex (typed x)).symm
    (vertexIndex (typed x) v)))).val
  rw [Equiv.symm_apply_apply]

private theorem zip_maps {A B C : Type} (xs : List A) (f : A → B) (g : A → C)
    (R : B → C → Prop) (h : ∀ a ∈ xs, R (f a) (g a)) :
    List.Forall₂ R (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact .cons (h a List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

private theorem zip_append {A B : Type} {R : A → B → Prop} {as cs : List A} {bs ds : List B}
    (ab : List.Forall₂ R as bs) (cd : List.Forall₂ R cs ds) : List.Forall₂ R (as++cs) (bs++ds) := by
  induction ab with
  | nil => exact cd
  | cons h _ ih => exact .cons h ih

private theorem cubes_codes (n : ℕ) :
    (QuarticEffectiveSteps.cubes n).map vectorCode = List.range (2^n) := by
  unfold QuarticEffectiveSteps.cubes
  rw [List.map_ofFn,← EIGNumericRuntime.finRange_vals,List.finRange,List.map_ofFn]
  exact congrArg List.ofFn (funext QuarticVertexNumbers.bitsAt_correct)

theorem side_words_exact (x : Shape) (room : 2^(sideDim x) ≤ x.1.length) :
    sideActionsWithCap x = (QuarticGeneratorEmit.sideActionsWithCap (sideDim x)).map (sidesWord x) := by
  have fit : sideDim x ≤ x.1.length := Nat.lt_two_pow_self.le.trans room
  unfold sideActionsWithCap sideCodes QuarticGeneratorEmit.sideActionsWithCap
  rw [QuarticCompilerSizes.cap_eq _ fit,EIGNumericRuntime.boundedRange_eq _ room,← cubes_codes (sideDim x)]
  simp [sidesWord, SideAction.crossing, SideAction.preserving, List.map_map, Function.comp_def,
    vectorCode_zero]

theorem realizations (x : Shape) (fits : Fits x) (positive : 0 < x.2.2.1)
    (pos : List (Positions (fun _ => x.2.1))) (tables : List Word)
    (directionsRead : directions x =
      pos.map (shiftWord x)) (sideRoom : 2^(sideDim x) ≤ x.1.length) :
    List.Forall₂ (Realizes x) (emissionWithCap x tables)
      (QuarticLiftGenerators.generators (QuarticGenerators.generators pos (tables.map (wireProfile x)))
        (QuarticGeneratorEmit.sideActionsWithCap (sideDim x))) := by
  unfold emissionWithCap QuarticLiftGenerators.generators QuarticGenerators.generators
  rw [directionsRead,side_words_exact x sideRoom,List.map_append]
  unfold QuarticNumericGenerators.kernel
  simp only [List.map_map,Function.comp_def]
  apply zip_append
  · apply zip_append
    · exact zip_maps pos _ _ _ (fun p _ => realizes_shift x p)
    · exact zip_maps tables _ _ _ (fun w _ => realizes_profile x fits positive w)
  · exact zip_maps _ _ _ _ (fun s _ => realizes_sides x s)

theorem images_exact (x : Shape) (fits : Fits x) (gs : List Generator) (ps : List (Equiv.Perm (U x)))
    (acts : List.Forall₂ (Realizes x) gs ps) :
    List.Forall₂ (fun g p => ∀ i : Fin (2^((typed x).d+(typed x).r)), image x g i.val = (p i).val)
      gs (ps.map (vertexIndex (typed x)).permCongr) := by
  induction acts with
  | nil => exact .nil
  | cons h _ ih => exact .cons (image_exact x fits _ _ h) ih

end RSGPaper.QuarticNumericGeneratorCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

namespace RSGPaper.QuarticNumericCompileOutput

open RSGRecognition
open QuarticCanonicalProfiles
open QuarticGraphReduction
open QuarticNumericEmitCorrect
open QuarticNumericKernelCorrect
open QuarticNumericGeneratorCorrect
open QuarticNumericAdjacencyCorrect
open QuarticNumericChartCorrect
open QuarticEffectiveExport
open QuarticEffectiveGraph
open QuarticEffectiveSteps
open QuarticCompiledPalette
open QuarticGuardTable
open QuarticGraphColors
open QuarticVertexNumbers
open EIGSiteChecks
open QuarticGraphSteps (Bit)

variable {s : ℕ}

theorem step_spec (clauses : List (Clause s)) (t : StepAt s) :
    t ∈ selectedSteps clauses ↔ Valid (selectedRules clauses) t := by
  unfold selectedSteps selectedRules
  rw [mem_validSteps _ (directions_correct _) clauses,rules_correct]
  exact (QuarticGuardReindex.valid_replace _ _ t).symm

private theorem evaluate_masks (b : QuarticNumericPalette.Base) (z : QuarticGraphSteps.Labels (fun _ => b.2.2))
    {nums : List ℕ} {maps : List (QuarticGraphSteps.Labels (fun _ => b.2.2) →ₗ[Bit] Bit)}
    (paired : List.Forall₂ (Mask b) nums maps) :
    QuarticNumericPalette.evaluateRows (QuarticNumericPalette.labelFuel b) (labelCode b z) nums =
      maps.map (fun m => EIGSiteChecks.toBool (m z)) := by
  unfold QuarticNumericPalette.evaluateRows
  induction paired with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,h z,ih]

theorem masks_encode (b : QuarticNumericPalette.Base) (R : Rules (fun _ => b.2.1) (fun _ => b.2.2))
    (t : QuarticGraphColors.Step (fun _ => b.2.1)) (step : QuarticNumericPalette.Step)
    (h : StepMask b R t step) : QuarticNumericPaletteCorrect.Encodes (x := b) R t step := by
  refine ⟨h.1,?_⟩
  intro labels
  rw [QuarticProfileKernel.rows_read,List.map_map]
  exact evaluate_masks b labels h.2

private theorem base_width (s : ℕ) (fuel : Word) :
    QuarticNumericPalette.posDim (base s fuel) + QuarticNumericPalette.labDim (base s fuel) =
      QuarticGraphSize.coloredExponent s := by
  unfold base QuarticNumericPalette.posDim QuarticNumericPalette.labDim
  simp only [posWidth,labWidth,QuarticChannelLayout.positionWidth,QuarticChannelLayout.labelWidth,
    QuarticChannelLayout.firstWidth,QuarticChannelLayout.nativeWidth,QuarticChannelLayout.fieldWidth,
    QuarticGraphSize.coloredExponent]
  omega

private theorem exponent_room (s : ℕ) (fuel : Word) (room : vertexCount s ≤ fuel.length) :
    2^(QuarticGraphSize.coloredExponent s) ≤ fuel.length := by
  apply le_trans _ room
  rw [size]
  exact Nat.pow_le_pow_right (by decide) (by omega)

attribute [local irreducible] operations QuarticCompiledPalette.raw selectedRules selectedSteps

private theorem zip_imp {A B : Type} {p q : A → B → Prop} {as : List A} {bs : List B}
    (paired : List.Forall₂ p as bs) (point : ∀ a b, p a b → q a b) : List.Forall₂ q as bs := by
  induction paired with
  | nil => exact .nil
  | cons h _ ih => exact .cons (point _ _ h) ih

theorem palette_exact (clauses : List (Clause s)) (fuel labels : Word)
    (ss : List QuarticNumericPalette.Step) (room : vertexCount s ≤ fuel.length)
    (steps : List.Forall₂ (StepMask (base s fuel) (selectedRules clauses)) (selectedSteps clauses) ss) :
    CorrectClasses (coloring s fuel labels ss) (QuarticEffectiveGraph.palette clauses) := by
  let b := base s fuel
  let ts := selectedSteps clauses
  let R := selectedRules clauses
  have fits : 2^(QuarticNumericPalette.posDim b + QuarticNumericPalette.labDim b) ≤ b.1.length := by
    rw [base_width]
    exact exponent_room s fuel room
  have valid (t : StepAt s) : t ∈ ts ↔ Valid R t := step_spec clauses t
  have equivalent : List.Forall₂ (QuarticNumericPaletteCorrect.Encodes (x := b) R) ts ss := by
    exact zip_imp steps (masks_encode b R)
  have dim : QuarticNumericPalette.posDim b + QuarticNumericPalette.labDim b ≤ b.1.length :=
    Nat.lt_two_pow_self.le.trans fits
  have fitP : QuarticNumericPalette.posDim b ≤ b.1.length := (Nat.le_add_right _ _).trans dim
  have fitL : QuarticNumericPalette.labDim b ≤ b.1.length := (Nat.le_add_left _ _).trans dim
  have raw_eq : QuarticCompiledPalette.raw (operations s) clauses = QuarticPalette.rawColor R :=
    by unfold R selectedRules; exact QuarticCompiledPalette.raw_correct _ _
  let verts := QuarticCompiledPalette.vertexList s
  let ks := QuarticEffectivePalette.keys verts (QuarticCompiledPalette.raw (operations s) clauses)
  have ordered : ∀ t ∈ ts, Valid R t := fun t h => (valid t).mp h
  have covers : ∀ t, Valid R t → t ∈ ts := fun t h => (valid t).mpr h
  have decoded := QuarticNumericPaletteCorrect.keys_exact (x := b) R ts ss equivalent ordered covers fits
  have keyOrder : ks = QuarticEffectivePalette.keys verts (QuarticPalette.rawColor R) :=
    congrArg (QuarticEffectivePalette.keys verts) raw_eq
  have keys : QuarticNumericPalette.keys b ss = ks.map (QuarticNumericPaletteCorrect.keyCode (posWidth s)) :=
    decoded.trans (congrArg (List.map (QuarticNumericPaletteCorrect.keyCode (posWidth s))) keyOrder.symm)
  intro u v
  let z : VertexAt s := u+v
  have raw := QuarticNumericPaletteCorrect.lookup_exact (x := b) R ts ss equivalent ordered covers fitP fitL z
  change QuarticNumericPalette.classNumber (QuarticNumericPalette.keys b ss)
      (QuarticNumericPalette.lookup b ss (QuarticNumericPaletteCorrect.positionCode (posWidth s) z.1,
        QuarticNumericPaletteCorrect.labelCode (labWidth s) z.2)) =
    QuarticNumericPaletteCorrect.indexCode ((QuarticEffectiveGraph.palette clauses).color u v)
  have key := raw.trans (congrArg (QuarticNumericPaletteCorrect.optionalCode b.2.1) (congrFun raw_eq z).symm)
  refine (congrArg₂ QuarticNumericPalette.classNumber keys key).trans ?_
  have found (k : QuarticPalette.Key (fun _ => posWidth s))
      (someKey : QuarticCompiledPalette.raw (operations s) clauses z=some k) : k ∈ ks := by
    apply List.mem_eraseDups.mpr
    exact List.mem_filterMap.mpr ⟨z,QuarticCompiledPalette.vertexList_all _ z,someKey⟩
  exact QuarticNumericPaletteCorrect.class_exact _ ks _ found

theorem chart_fits (s : ℕ) (fuel : Word) (room : vertexCount s ≤ fuel.length) :
    Fits (shape s fuel) := by
  let x := shape s fuel
  have loose : QuarticNumericChart.posDim x+1+(QuarticNumericChart.labDim x+QuarticNumericChart.sideDim x) ≤ fuel.length :=
    (Nat.lt_two_pow_self (n := (QuarticEffectiveGraph.chart s).d+(QuarticEffectiveGraph.chart s).r)).le.trans room
  change QuarticNumericChart.posDim x+1 ≤ fuel.length ∧ QuarticNumericChart.labDim x+QuarticNumericChart.sideDim x ≤ fuel.length
  exact ⟨(Nat.le_add_right _ _).trans loose,(Nat.le_add_left _ _).trans loose⟩

theorem exact_bins (clauses : List (Clause s)) (fuel labels : Word) (room : vertexCount s ≤ fuel.length)
    (i : Fin (numColors clauses)) :
    QuarticNumericPlanting.bin (fuel,labels,labelDimension s) i.val =
      ColorRemovalWordPlan.bins labels (labelDimension s) i.val := by
  have bound : labelDimension s+2 ≤ fuel.length := by
    apply le_trans _ room
    rw [size]
    refine le_trans ?_ (Nat.lt_two_pow_self (n := 17*QuarticGraphSize.coloredExponent s+1)).le
    have positive : 0 < QuarticGraphSize.coloredExponent s := by unfold QuarticGraphSize.coloredExponent; omega
    unfold labelDimension
    omega
  have pos := i.isLt
  have index : i.val+1 ≤ fuel.length :=
    (Nat.succ_le_of_lt pos).trans ((colors_bound clauses).trans (exponent_room s fuel room))
  exact QuarticNumericPlanting.bin_correct _ _ bound index

theorem adjacency_exact (clauses : List (Clause s)) (fuel labels : Word)
    (ss : List QuarticNumericPalette.Step) (room : vertexCount s ≤ fuel.length)
    (steps : List.Forall₂ (StepMask (base s fuel) (selectedRules clauses)) (selectedSteps clauses) ss)
    (i j : Fin (vertexCount s)) :
    QuarticNumericEmit.adjacency (coloring s fuel labels ss) i.val j.val =
      @decide ((numbered clauses labels).Adj i j) (decAdj clauses labels i j) := by
  let C := QuarticEffectiveGraph.chart s
  let e := vertexIndex C
  let u := e.symm i
  let v := e.symm j
  have ei : e u=i := e.apply_symm_apply i
  have ej : e v=j := e.apply_symm_apply j
  rw [← ei,← ej]
  have actual := QuarticNumericAdjacencyCorrect.adjacency_exact (x := coloring s fuel labels ss)
    (chart_fits s fuel room) (QuarticEffectiveGraph.palette clauses) (palette_exact clauses fuel labels ss room steps)
    (fun i => ColorRemovalWordPlan.bins labels (labelDimension s) i.val) (exact_bins clauses fuel labels room) u v
  refine actual.trans ?_
  apply Bool.eq_iff_iff.mpr
  have read := ColorRemovalWordPlan.adjacent_correct (QuarticEffectiveGraph.palette clauses)
    (fun a b => decide (a=b)) (fun k => ColorRemovalWordPlan.bins labels (labelDimension s) k.val)
    (fun a b => by simp) u v
  refine read.trans ?_
  letI : Decidable ((numbered clauses labels).Adj (e u) (e v)) := decAdj clauses labels (e u) (e v)
  rw [decide_eq_true_eq]
  change (QuarticEffectiveGraph.graph labels clauses).Adj u v ↔
    (QuarticEffectiveGraph.graph labels clauses).Adj (e.symm (e u)) (e.symm (e v))
  rw [e.symm_apply_apply,e.symm_apply_apply]

theorem images (clauses : List (Clause s)) (fuel table : Word) (width : table.length = TableWidth s)
    (ss : List QuarticNumericPalette.Step) (room : vertexCount s ≤ fuel.length)
    (steps : List.Forall₂ (StepMask (base s fuel) (selectedRules clauses)) (selectedSteps clauses) ss) :
    List.Forall₂ (fun g p => ∀ i : Fin (vertexCount s),
      QuarticNumericGenerators.image (shape s fuel) g i.val = (p i).val)
      (numericGeneratorsWithCap s fuel table ss) (numberedGeneratorsWithCap clauses table width) := by
  let b := base s fuel
  let x := shape s fuel
  let E := addressesOf b table width
  let ts := selectedSteps clauses
  let R := selectedRules clauses
  let targets := QuarticEffectiveSteps.positions (posWidth s)
  have dims : QuarticNumericPalette.posDim b + QuarticNumericPalette.labDim b = QuarticGraphSize.coloredExponent s :=
    base_width s fuel
  have max : 2^(QuarticNumericPalette.posDim b + QuarticNumericPalette.labDim b) ≤ fuel.length := by
    rw [dims]
    exact exponent_room s fuel room
  have pRoom : 2^(QuarticNumericPalette.posDim b) ≤ b.1.length :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans max
  have lFit : QuarticNumericPalette.labDim b ≤ b.1.length :=
    (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self.le.trans max)
  have positive : 0 < labWidth s := by
    simp only [labWidth,QuarticChannelLayout.labelWidth,QuarticChannelLayout.positionWidth,
      QuarticChannelLayout.firstWidth,QuarticChannelLayout.nativeWidth,QuarticChannelLayout.fieldWidth]
    omega
  let tables := QuarticKernelRuntime.generators
    (table,(QuarticProfileMatrix.equations E R ts targets).map EIGLinearSystem.row)
  have encoded : QuarticNumericKernel.generators (b,table,ss) = tables := by
    unfold QuarticNumericKernel.generators tables
    rw [matrix_exact b pRoom lFit positive table width R ts ss steps]
    rfl
  have dirRead : QuarticNumericGenerators.directions x = targets.map (shiftWord x) := by
    change (QuarticNumericKernel.positions b).map _ = _
    rw [positions_exact b pRoom,List.map_map]
    rfl
  have sideRoom : 2^(QuarticNumericChart.sideDim x) ≤ x.1.length := by
    apply le_trans _ room
    rw [size]
    have h : QuarticNumericChart.sideDim x ≤ 17*QuarticGraphSize.coloredExponent s+1 := by
      change 16*QuarticGraphSize.coloredExponent s ≤ _
      omega
    exact Nat.pow_le_pow_right (by decide) h
  have generates := realizations x (chart_fits s fuel room) positive targets tables dirRead sideRoom
  have targetList : generatorsWithCap clauses table width =
      QuarticLiftGenerators.generators (QuarticGenerators.generators targets (tables.map (wireProfile x)))
        (QuarticGeneratorEmit.sideActionsWithCap (QuarticNumericChart.sideDim x)) := by
    unfold generatorsWithCap baseGenerators QuarticGeneratorEmit.coloredGenerators QuarticGeneratorEmit.kernelProfiles
    simp only [tables,R,ts,selectedRules,selectedSteps,targets,E,addressesOf,base]
    rfl
  unfold numericGeneratorsWithCap numberedGeneratorsWithCap
  rw [encoded,targetList]
  exact images_exact x (chart_fits s fuel room) _ _ generates

theorem exact_with_generator_cap (clauses : List (Clause s)) (fuel labels table : Word) (width : table.length = TableWidth s)
    (ss : List QuarticNumericPalette.Step) (room : vertexCount s ≤ fuel.length)
    (steps : List.Forall₂ (StepMask (base s fuel) (selectedRules clauses)) (selectedSteps clauses) ss) :
    QuarticNumericEmit.encode (coloring s fuel labels ss) (numericGeneratorsWithCap s fuel table ss) =
      emitWithCap clauses labels table width := by
  let X := coloring s fuel labels ss
  let G := numbered clauses labels
  let gs := numericGeneratorsWithCap s fuel table ss
  let ps := numberedGeneratorsWithCap clauses table width
  have has : HasRoom X.1 := room
  have edge := adjacency_exact clauses fuel labels ss room steps
  have img := images clauses fuel table width ss room steps
  have result := output_exact X has G (decAdj clauses labels) gs ps edge img
  exact result

end RSGPaper.QuarticNumericCompileOutput

end


theorem solution :
∀ {s : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause s)) (fuel labels table : RSGRecognition.Word)
  (width : List.length table = RSGPaper.QuarticEffectiveExport.TableWidth s)
  (ss : List RSGPaper.QuarticNumericPalette.Step),
  RSGPaper.QuarticEffectiveExport.vertexCount s ≤ List.length fuel →
    List.Forall₂
        (RSGPaper.QuarticNumericKernelCorrect.StepMask (RSGPaper.QuarticNumericCompileOutput.base s fuel)
          (RSGPaper.QuarticNumericCompileOutput.selectedRules clauses))
        (RSGPaper.QuarticNumericCompileOutput.selectedSteps clauses) ss →
      RSGPaper.QuarticNumericEmit.encode (RSGPaper.QuarticNumericCompileOutput.coloring s fuel labels ss)
          (RSGPaper.QuarticNumericCompileOutput.numericGeneratorsWithCap s fuel table ss) =
        RSGPaper.QuarticEffectiveExport.emitWithCap clauses labels table width := by
  exact RSGPaper.QuarticNumericCompileOutput.exact_with_generator_cap
