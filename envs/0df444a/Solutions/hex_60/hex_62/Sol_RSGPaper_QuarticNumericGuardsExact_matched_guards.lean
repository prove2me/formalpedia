-- Prove2me | solution 1 for RSGPaper.QuarticNumericGuardsExact.matched_guards
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:28:50.341635+00:00
-- url     : https://prove2.me/submissions/e5260ac8-5d15-495e-b355-1dedd7a0d427

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_83.hex_8f.Thm_RSGPaper_QuarticNumericAuxClauseLists_auxiliary_list
import Theorems.hex_1f.hex_38.Thm_RSGPaper_QuarticNumericClauseRowsCorrect_quadratic_list
import Theorems.hex_67.hex_39.Thm_RSGPaper_QuarticNumericQuadraticLists_second_scalars
import Theorems.hex_4e.hex_21.Thm_RSGPaper_QuarticNumericTripleLists_fixed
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
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Card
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
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size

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

@[simp] theorem fromBool_false : fromBool false = 0 := rfl

theorem toBool_injective : Function.Injective toBool :=
  fun _ _ eq => (fromBool_toBool _).symm.trans ((congrArg fromBool eq).trans (fromBool_toBool _))

theorem toBool_and (a b : Bit) : toBool (a * b) = (toBool a && toBool b) := by revert a b; decide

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

namespace RSGPaper.EIGRawCoefficients

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open EIGBinaryAddress
open EIGNumericRuntime
open EIGNumericBits
open EIGSiteChecks
open EIGLinearSystem (toBool_add)

open VIGSATParser (Clauses list_all_poly)
open scoped BigOperators

theorem xorFold_bits (xs : List Bool) (start : Bool) :
    xs.foldl (fun x y => x ^^ y) start = toBool (fromBool start + (xs.map fromBool).sum) := by
  induction xs generalizing start with
  | nil => simp
  | cons b xs ih =>
    rw [List.foldl_cons, ih]
    have l : fromBool (start ^^ b) = fromBool start + fromBool b := by
      apply toBool_injective
      simp [toBool_add]
    rw [l, List.map_cons, List.sum_cons, add_assoc]

end RSGPaper.EIGRawCoefficients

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
open EIGRawCoefficients (xorSum xorFold_bits)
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

namespace RSGPaper.QuarticClauseBit

open RSGRecognition
open BooleanMonomials
open CubicGauge

variable {k : ℕ}

def keep (g : Fin k → Fin 4) (side : Fin 4) (x : Cube k) : Cube k :=
  fun i => if g i = side then x i else 0

theorem add_omit (g : Fin k → Fin 4) (side : Fin 4) (x : Cube k) :
    x + excludeGroup g side x = keep g side x := by
  funext i
  have twice : ∀ b : Bit, b+b=0 := by decide
  by_cases h : g i = side <;> simp [keep,excludeGroup,h,twice]

end RSGPaper.QuarticClauseBit

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticNativeSecond

open BooleanMonomials
open QuarticChannelLayout
open QuarticFieldCoordinates

theorem dot_split (n m : ℕ) (x y : Cube (n+m)) :
    CubicGauge.dot x y = CubicGauge.dot ((splitCube n m) x).1 ((splitCube n m) y).1 +
      CubicGauge.dot ((splitCube n m) x).2 ((splitCube n m) y).2 := by
  unfold CubicGauge.dot
  exact Fin.sum_univ_add (fun j => x j*y j)

end RSGPaper.QuarticNativeSecond

end

section

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace RSGPaper.QuarticMask

open BooleanMonomials
open CubicGauge
open QuarticFirstPolar

variable {k : ℕ}

theorem project_read (keep : Fin k → Bool) (x : Cube k) (i : Fin k) :
    project keep x i = if keep i then x i else 0 := by
  cases h : keep i <;> simp [project,h]

end RSGPaper.QuarticMask

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticLiteralDirection

open BooleanMonomials
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticNativeSecond
open QuarticSliceCoefficients

end RSGPaper.QuarticLiteralDirection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticProjectedData

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticPrimaryLayout
open QuarticNativeSecond

theorem read_at (side : ℕ) (x : Position side) (i : Fin (dataWidth side)) :
    read side x i = x.1 ((layout side).dataInput i) := rfl

end RSGPaper.QuarticProjectedData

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

theorem pack_list {n : ℕ} (x : QuarticBinaryField.Word n) :
    OAI.MetricKMedian.Binary.Word.value (List.ofFn x) = pack x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ,OAI.MetricKMedian.Binary.Word.value_cons,ih]; rfl

theorem index_map {A : Type} (n : ℕ) (f : ℕ → A) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i.val := by
  rw [← finRange_vals,List.map_map]
  simp only [List.finRange,List.map_ofFn,Function.comp_def]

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

end RSGPaper.QuarticNumericLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticNumericDataCorrect

open QuarticNumericData
open QuarticChannelLayout
open QuarticFiniteIndex

theorem index_core {side : ℕ} (g : Group) (i : Fin (side+1)) :
    (dataIndex side (.inl (g,i))).val = core side g.val i.val := by
  change i.val+(side+1)*g.val = g.val*(side+1)+i.val
  ring

theorem index_selector {side : ℕ} (p : Pair) :
    (dataIndex side (QuarticChannelLayout.selector p)).val = QuarticNumericData.selector side (pairIndex p).val := by
  change 4*(side+1)+(pairIndex p).val = _
  rfl

theorem index_aux {side : ℕ} (p : Pair) (b : Bool) (i : Fin (side+1)) :
    (dataIndex side (auxiliary p b i)).val = aux side (pairIndex p).val b.toNat i.val := by
  cases b
  · change 4*(side+1)+(6+(i.val+(side+1)*0+2*(side+1)*(pairIndex p).val)) = _
    unfold aux
    simp [Bool.toNat] <;> ring
  · change 4*(side+1)+(6+(i.val+(side+1)*1+2*(side+1)*(pairIndex p).val)) = _
    unfold aux
    simp [Bool.toNat] <;> ring

theorem first_read (p : Pair) : firstGroup (pairIndex p).val = p.val.1.val := by revert p; decide

theorem second_read (p : Pair) : secondGroup (pairIndex p).val = p.val.2.val := by revert p; decide

private theorem core_small {side : ℕ} (g : Group) (i : Fin (side+1)) : core side g.val i.val < 4*(side+1) := by
  have lower : g.val+1 ≤ 4 := g.isLt
  have upper := Nat.mul_le_mul_right (side+1) lower
  rw [Nat.add_mul,one_mul] at upper
  unfold core
  omega

theorem group_read {side : ℕ} (i : DataIndex side) :
    group side (dataIndex side i).val = (dataGroup i).val := by
  rcases i with ⟨g,i⟩ | p | ⟨p,b,i⟩
  · rw [index_core]
    unfold group
    dsimp only
    rw [if_pos (core_small g i),core,Nat.mul_comm g.val,Nat.mul_add_div (Nat.succ_pos side),Nat.div_eq_of_lt i.isLt,add_zero]
    rfl
  · change group side (dataIndex side (QuarticChannelLayout.selector p)).val = p.val.1.val
    rw [index_selector]
    unfold group QuarticNumericData.selector
    dsimp only
    have inside : 4*(side+1)+(pairIndex p).val < 4*(side+1)+6 := by have := (pairIndex p).isLt; omega
    rw [if_neg (by omega),if_pos inside,Nat.add_sub_cancel_left,first_read]
  · change group side (dataIndex side (auxiliary p b i)).val = p.val.2.val
    rw [index_aux]
    unfold group aux
    dsimp only
    rw [if_neg (by omega),if_neg (by omega),Nat.add_assoc (4*(side+1)+6),
      Nat.add_sub_cancel_left,Nat.mul_comm (2*(pairIndex p).val+b.toNat),Nat.mul_add_div (Nat.succ_pos side),Nat.div_eq_of_lt i.isLt,add_zero]
    have read : (2*(pairIndex p).val+b.toNat)/2 = (pairIndex p).val := by cases b <;> simp [Bool.toNat] <;> omega
    rw [read,second_read]

open RSGRecognition
open ChartNumericInput
open EIGSiteChecks
open BooleanMonomials

theorem group_coord (side : ℕ) (i : Fin (dataWidth side)) :
    group side i.val = (QuarticLiteralDirection.group side i).val := by
  let j := (dataIndex side).symm i
  have indexEq : dataIndex side j=i := (dataIndex side).apply_symm_apply i
  have read := group_read j
  rw [indexEq] at read
  simpa [QuarticLiteralDirection.group,QuarticSliceCoefficients.index,j] using read

theorem exclude_correct (fuel : Word) {side : ℕ} (room : dataWidth side ≤ fuel.length)
    (selected : Group) (x : QuarticLiteralDirection.Data side) :
    exclude fuel side selected.val (vectorCode x) =
      vectorCode (QuarticClauseBit.excludeGroup (QuarticLiteralDirection.group side) selected x) := by
  have len : (widthTokens fuel side).length = dataWidth side := by simp [widthTokens,coreWidth,List.length_take,Nat.min_eq_left room]
  unfold exclude QuarticNumericField.indices
  rw [len,QuarticNumericField.index_map,QuarticNumericField.pack_list]
  unfold QuarticNumericField.pack vectorCode
  congr 1
  funext i
  unfold excludeBit QuarticClauseBit.excludeGroup
  rw [group_coord]
  have bit := EIGNumericBits.number_testBit (dataWidth side) (fun j => decide (x j=1)) i
  rw [bit]
  by_cases same : QuarticLiteralDirection.group side i=selected
  · simp [same]
  · have different : (QuarticLiteralDirection.group side i).val ≠ selected.val := fun q => same (Fin.ext q)
    simp [same,different]

end RSGPaper.QuarticNumericDataCorrect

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

theorem xorRange {n : ℕ} (bits : ℕ → Bool) (terms : Fin n → Bit)
    (point : ∀ i : Fin n, fromBool (bits i.val) = terms i) :
    xorSum ((List.range n).map bits) = toBool (∑ i, terms i) := by
  unfold xorSum
  rw [xorFold_bits,fromBool_false,zero_add,MatrixBits.ofFn_map_range,List.map_ofFn,List.sum_ofFn]
  exact congrArg toBool (Finset.sum_congr rfl (fun i _ => point i))

theorem dot_correct (w : Word) {n : ℕ} (size : w.length=n) (v z : Pos n) :
    QuarticNumericPalette.dot w (vectorCode v) (vectorCode z) = toBool (∑ i, v i*z i) := by
  unfold QuarticNumericPalette.dot
  rw [size]
  apply xorRange
  intro i
  rw [codeBit,codeBit,← toBool_and,fromBool_toBool]

theorem slice_prefix (fuel : Word) {n m : ℕ} (room : m ≤ fuel.length)
    (a : Pos n) (b : Pos m) (range : m ≤ n)
    (reads : ∀ j : Fin m, b j = a (Fin.castLE range j)) :
    slice fuel 0 m (vectorCode a) = vectorCode b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < m
  · let i : Fin m := ⟨j,h⟩
    have first := sliceBit fuel (start := 0) (Nat.zero_le _) room (vectorCode a) i
    rw [Nat.zero_add,show i.val=(Fin.castLE range i).val from rfl,codeBit a (Fin.castLE range i)] at first
    exact first.trans (by rw [codeBit b i,reads])
  · have small : slice fuel 0 m (vectorCode a) < 2^m := by
      unfold slice
      rw [cap_eq _ room]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))),
      codeBit_out b (Nat.le_of_not_gt h)]

theorem prefix_padded {n m : ℕ} (a : Pos n) (b : Pos m) (range : m ≤ n)
    (reads : ∀ j : Fin n, a j = if h : j.val < m then b ⟨j.val,h⟩ else 0) :
    vectorCode a = vectorCode b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases small : j < m
  · have large : j < n := small.trans_le range
    rw [show (vectorCode a).testBit j = toBool (a ⟨j,large⟩) from codeBit a ⟨j,large⟩,
      show (vectorCode b).testBit j = toBool (b ⟨j,small⟩) from codeBit b ⟨j,small⟩,reads,dif_pos small]
  · by_cases h : j < n
    · rw [show (vectorCode a).testBit j = toBool (a ⟨j,h⟩) from codeBit a ⟨j,h⟩,reads,
        dif_neg small,codeBit_out b (Nat.le_of_not_gt small)]
      rfl
    · rw [codeBit_out a (Nat.le_of_not_gt h),codeBit_out b (Nat.le_of_not_gt small)]

end RSGPaper.QuarticNumericCoordinates

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace RSGPaper.QuarticNumericNativeCorrect

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericLayout
open QuarticNumericCoordinates
open QuarticChannelLayout
open QuarticCompilerSizes
open QuarticCanonicalProfiles

theorem field_width (side : ℕ) : fieldSize side = fieldWidth (dataWidth side) := by
  unfold fieldSize fieldWidth QuarticNumericData.coreWidth
  omega

theorem native_width (side : ℕ) : nativeSize side = firstWidth side := by
  unfold nativeSize firstWidth nativeWidth
  rw [field_width]
  omega

theorem position_width (side : ℕ) : positionSize side = posWidth side := by
  unfold positionSize posWidth positionWidth
  rw [native_width]
  omega

theorem one_code (bit : Bit) : vectorCode (oneCube.symm bit) = (EIGSiteChecks.toBool bit).toNat := by
  revert bit
  decide

theorem native_fit (x : Config) (room : Room x) : firstWidth x.2.1 ≤ x.1.length := by
  apply le_trans _ room
  unfold posWidth positionWidth
  omega

theorem data_fit (x : Config) (room : Room x) : dataWidth x.2.1 ≤ x.1.length := by
  apply le_trans _ (native_fit x room)
  unfold firstWidth nativeWidth fieldWidth
  omega

theorem assemble_exact (x : Config) (room : Room x) (p : QuarticLiteralDirection.Position x.2.1) :
    assemble x (vectorCode p.1) (vectorCode p.2.1) (EIGSiteChecks.toBool p.2.2) = nativeCode x.2.1 p := by
  let n := firstWidth x.2.1
  unfold assemble nativeCode
  rw [native_width,← one_code p.2.2]
  rw [splice_correct _ (native_fit x room),splice_correct _ (native_fit x room)]
  rfl

theorem lower_exact (x : Config) (room : Room x) (p : QuarticLiteralDirection.Position x.2.1) :
    lower x (nativeCode x.2.1 p) = vectorCode p.1 := by
  let n := firstWidth x.2.1
  let a := (splitCube n 1).symm (p.2.1,oneCube.symm p.2.2)
  rw [lower,native_width]
  change slice x.1 0 n (vectorCode ((splitCube n (n+1)).symm (p.1,a))) = _
  have h := slice_low x.1 (n := n) (m := n+1) (native_fit x room) ((splitCube n (n+1)).symm (p.1,a))
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

theorem upper_exact (x : Config) (room : Room x) (p : QuarticLiteralDirection.Position x.2.1) :
    upper x (nativeCode x.2.1 p) = vectorCode p.2.1 := by
  let n := firstWidth x.2.1
  let a := (splitCube n 1).symm (p.2.1,oneCube.symm p.2.2)
  have fit : n ≤ x.1.length := native_fit x room
  have q : nativeCode x.2.1 p = 2^n*vectorCode a+vectorCode p.1 := by
    change vectorCode ((splitCube n (n+1)).symm (p.1,a)) = _
    have h := splice_correct x.1 fit p.1 a
    rw [splice,cap_eq _ fit] at h
    exact h.symm
  have quotient : (nativeCode x.2.1 p) / cap x.1 n = vectorCode a := by
    rw [q,cap_eq _ fit,Nat.mul_add_div (Nat.two_pow_pos n),Nat.div_eq_of_lt (vectorCode_lt p.1),add_zero]
  rw [upper,native_width,slice]
  change (nativeCode x.2.1 p / cap x.1 n) % cap x.1 n = _
  rw [quotient]
  have low := slice_low x.1 (m := 1) fit a
  unfold slice at low
  rw [cap_eq _ (Nat.zero_le _),pow_zero,Nat.div_one] at low
  rw [low,show (splitCube n 1) a = (p.2.1,oneCube.symm p.2.2) from LinearEquiv.apply_symm_apply _ _]

theorem high_exact (x : Config) (p : QuarticLiteralDirection.Position x.2.1) :
    high x (nativeCode x.2.1 p) = EIGSiteChecks.toBool p.2.2 := by
  let n := firstWidth x.2.1
  let a := (splitCube n 1).symm (p.2.1,oneCube.symm p.2.2)
  let pBits : Cube (n+(n+1)) := (splitCube n (n+1)).symm (p.1,a)
  let i := (Fin.natAdd n ((0 : Fin 1).natAdd n))
  have idx : i.val = 2*n := by simp [i]; omega
  rw [high,native_width]
  change (vectorCode pBits).testBit (2*n) = _
  have h := codeBit pBits i
  rw [idx] at h
  rw [h]
  have outer := congrArg (fun as : Cube n × Cube (n+1) => as.2 ((0 : Fin 1).natAdd n))
    ((splitCube n (n+1)).apply_symm_apply (p.1,a))
  have inner := congrArg (fun as : Cube n × Cube 1 => as.2 0)
    ((splitCube n 1).apply_symm_apply (p.2.1,oneCube.symm p.2.2))
  change pBits i = a ((0 : Fin 1).natAdd n) at outer
  change a ((0 : Fin 1).natAdd n) = p.2.2 at inner
  rw [outer,inner]
theorem dot_native (x : Config) (room : Room x) (a b : QuarticLiteralDirection.U x.2.1) :
    dotNative x (vectorCode a) (vectorCode b) = EIGSiteChecks.toBool (CubicGauge.dot a b) := by
  unfold dotNative
  exact dot_correct _ (by rw [nativeTokens,native_width,List.length_take,Nat.min_eq_left (native_fit x room)]) a b

theorem unit_exact (x : Config) {n : ℕ} (fit : n ≤ x.1.length) (i : Fin n) :
    unit x i.val = vectorCode (EIGLinearSystem.basis i) := by
  rw [unit,cap_eq _ (i.isLt.le.trans fit)]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_two_pow]
  by_cases inside : k < n
  · rw [show (vectorCode (EIGLinearSystem.basis i)).testBit k =
      EIGSiteChecks.toBool (EIGLinearSystem.basis i ⟨k,inside⟩) from codeBit _ ⟨k,inside⟩]
    by_cases eq : i.val=k
    · have same : i = (⟨k,inside⟩ : Fin n) := Fin.ext eq
      subst i
      simp [EIGLinearSystem.basis,EIGSiteChecks.toBool]
    · have ne : (⟨k,inside⟩ : Fin n) ≠ i := fun same => eq (congrArg Fin.val same.symm)
      simp [eq,EIGLinearSystem.basis,Pi.single_eq_of_ne ne,EIGSiteChecks.toBool]
  · have eq : i.val ≠ k := fun e => inside (e ▸ i.isLt)
    rw [decide_eq_false eq,codeBit_out _ (Nat.le_of_not_gt inside)]

theorem pairing_exact (x : Config) (room : Room x) (p q : QuarticLiteralDirection.Position x.2.1) :
    pairing x (nativeCode x.2.1 p) (nativeCode x.2.1 q) = EIGSiteChecks.toBool (QuarticFirstPolar.pairing p q) := by
  let n := firstWidth x.2.1
  let E := positionEquiv n
  have width : (tokens x).length = positionWidth n := by
    rw [tokens,position_width,List.length_take,Nat.min_eq_left room]
  unfold pairing nativeCode
  rw [dot_correct _ width]
  apply congrArg EIGSiteChecks.toBool
  change CubicGauge.dot (E.symm p) (E.symm q) = _
  refine (QuarticNativeSecond.dot_split n (n+1) (E.symm p) (E.symm q)).trans ?_
  have first (a : QuarticLiteralDirection.Position x.2.1) :
      (splitCube n (n+1)) (E.symm a) = (a.1,(splitCube n 1).symm (a.2.1,oneCube.symm a.2.2)) :=
    LinearEquiv.apply_symm_apply _ _
  rw [first p,first q]
  simp only [Prod.fst,Prod.snd]
  rw [QuarticNativeSecond.dot_split n 1,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  simp [QuarticFirstPolar.pairing,CubicGauge.dot,oneCube,add_assoc]
  rfl

theorem data_exact (x : Config) (room : Room x) (p : QuarticLiteralDirection.Position x.2.1) :
    dataPart x (nativeCode x.2.1 p) = vectorCode (QuarticProjectedData.read x.2.1 p) := by
  unfold dataPart nativeCode QuarticNumericData.coreWidth
  apply slice_prefix _ (data_fit x room) _ _ (by unfold positionWidth firstWidth nativeWidth fieldWidth; omega)
  intro j
  rw [QuarticProjectedData.read_at]
  have eq := congrArg Prod.fst ((positionEquiv (firstWidth x.2.1)).apply_symm_apply p)
  change (splitCube (firstWidth x.2.1) (firstWidth x.2.1+1)
    ((positionEquiv (firstWidth x.2.1)).symm p)).1 = p.1 at eq
  have atJ := congrFun eq ((layout x.2.1).dataInput j)
  exact atJ.symm

theorem native_low (x : Config) (room : Room x) (u : QuarticLiteralDirection.U x.2.1) :
    nativeCode x.2.1 (u,0,0) = vectorCode u := by
  have packing := assemble_exact x room ((u,0,0) : QuarticLiteralDirection.Position x.2.1)
  change assemble x (vectorCode u) (vectorCode (0 : QuarticLiteralDirection.U x.2.1)) false = _ at packing
  rw [← packing,vectorCode_zero,assemble]
  simp [splice]

theorem data_u (x : Config) (room : Room x) (u : QuarticLiteralDirection.U x.2.1) :
    dataPart x (vectorCode u) = vectorCode (QuarticProjectedData.read x.2.1 (u,0,0)) := by
  rw [← native_low x room u]
  exact data_exact x room (u,0,0)

theorem mask_exact (x : Config) (room : Room x) (u : QuarticLiteralDirection.U x.2.1) :
    masked x (vectorCode u) = vectorCode (QuarticLiteralDirection.mask x.2.1 u) := by
  let s := x.2.1
  let low := QuarticProjectedData.read s (u,0,0)
  change (dataPart x (vectorCode u) ^^^ QuarticNumericData.exclude x.1 s 0 (dataPart x (vectorCode u))) = _
  rw [data_u x room]
  have exclude := QuarticNumericDataCorrect.exclude_correct x.1 (data_fit x room) (0 : Group) low
  change QuarticNumericData.exclude x.1 s 0 (vectorCode low) = _ at exclude
  change (vectorCode low ^^^ QuarticNumericData.exclude x.1 s 0 (vectorCode low)) = _
  rw [exclude,← vectorCode_add,QuarticClauseBit.add_omit]
  symm
  apply prefix_padded (range := by change dataWidth x.2.1 ≤ firstWidth x.2.1; unfold firstWidth nativeWidth fieldWidth; omega)
  intro i
  rw [QuarticLiteralDirection.mask,QuarticMask.project_read,QuarticLiteralDirection.keepFirst]
  by_cases h : i.val < dataWidth s
  · rw [dif_pos h,dif_pos h]
    simp only [QuarticClauseBit.keep,decide_eq_true_eq]
    have idx : (layout s).dataInput (⟨i.val,h⟩ : Fin (dataWidth s)) = i := Fin.ext rfl
    unfold low
    rw [QuarticProjectedData.read_at,idx]
  · rw [dif_neg h,dif_neg h]
    rfl

private theorem select_exact {n : ℕ} (h : Bit) (u : Cube n) :
    select (EIGSiteChecks.toBool h) (vectorCode u) = vectorCode (h•u) := by
  have range : ∀ b : Bit, b=0 ∨ b=1 := by decide
  rcases range h with rfl|rfl <;> simp [select,EIGSiteChecks.toBool,vectorCode_zero]

theorem first_profile_exact (x : Config) (room : Room x) (p : QuarticLiteralDirection.Position x.2.1) :
    firstProfile x (nativeCode x.2.1 p) = nativeCode x.2.1 (QuarticLiteralDirection.firstProfile x.2.1 p) := by
  unfold firstProfile
  simp only [lower_exact x room,upper_exact x room,high_exact,dot_native x room]
  unfold profilePart
  rw [select_exact,select_exact,mask_exact x room,mask_exact x room,← vectorCode_add,← vectorCode_add]
  let model : QuarticLiteralDirection.Position x.2.1 :=
    (p.2.2 • p.2.1 + QuarticLiteralDirection.mask x.2.1 p.2.1,
      p.2.2 • p.1 + QuarticLiteralDirection.mask x.2.1 p.1,CubicGauge.dot p.1 p.2.1)
  refine (assemble_exact x room model).trans ?_
  apply congrArg (nativeCode x.2.1)
  change model = (model.1,model.2.1,model.2.2+0)
  rw [add_zero]

end RSGPaper.QuarticNumericNativeCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace RSGPaper.QuarticNumericLocalForms

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericNativeCorrect
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericCoordinates
open QuarticNumericLocalRows
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticLiteralDirection (Data Position)

theorem position_fit (x : Config) (room : LabFits x) : Room x := by
  change dataWidth x.2.1+(posWidth x.2.1+posWidth x.2.1) ≤ x.1.length at room
  change posWidth x.2.1 ≤ x.1.length
  omega

theorem label_splice (x : Config) (fit : LabFits x)
    (u : Data x.2.1) (v w : Position x.2.1) :
    vectorCode (labelCube x.2.1 (u,v,w)) =
      splice x.1 (dataWidth x.2.1) (vectorCode u)
        (splice x.1 (posWidth x.2.1) (nativeCode x.2.1 v) (nativeCode x.2.1 w)) := by
  let n := posWidth x.2.1
  let lo : Cube n := (positionEquiv (firstWidth x.2.1)).symm v
  let hi : Cube n := (positionEquiv (firstWidth x.2.1)).symm w
  let tail := (splitCube n n).symm (lo,hi)
  have inner := splice_correct x.1 (position_fit x fit) lo hi
  have outer := splice_correct x.1 (data_fit x (position_fit x fit)) u tail
  calc
    vectorCode (labelCube x.2.1 (u,v,w)) = vectorCode ((splitCube (dataWidth x.2.1) (n+n)).symm (u,tail)) := rfl
    _ = splice x.1 (dataWidth x.2.1) (vectorCode u) (vectorCode tail) := outer.symm
    _ = _ := congrArg (splice x.1 (dataWidth x.2.1) (vectorCode u)) inner.symm

theorem first_mask_exact (x : Config) (fit : LabFits x) (p : Position x.2.1) :
    firstMask x (nativeCode x.2.1 p) = vectorCode (labelCube x.2.1 (0,p,0)) := by
  have zero : nativeCode x.2.1 (0 : Position x.2.1) = 0 := by simp [nativeCode,vectorCode_zero]
  rw [label_splice x fit,vectorCode_zero,zero,firstMask]
  simp [splice,QuarticNumericData.coreWidth]

theorem data_mask_exact (x : Config) (fit : LabFits x) (p : Data x.2.1) :
    vectorCode p = vectorCode (labelCube x.2.1 (p,0,0)) := by
  have zero : nativeCode x.2.1 (0 : Position x.2.1) = 0 := by simp [nativeCode,vectorCode_zero]
  rw [label_splice x fit,zero]
  simp [splice]

theorem native_dot (side : ℕ) (p q : Position side) :
    CubicGauge.dot ((positionEquiv (firstWidth side)).symm p) ((positionEquiv (firstWidth side)).symm q) =
      QuarticFirstPolar.pairing p q := by
  let n := firstWidth side
  let E := positionEquiv n
  change CubicGauge.dot (E.symm p) (E.symm q) = _
  refine (QuarticNativeSecond.dot_split n (n+1) (E.symm p) (E.symm q)).trans ?_
  have first (a : Position side) :
      (splitCube n (n+1)) (E.symm a) = (a.1,(splitCube n 1).symm (a.2.1,oneCube.symm a.2.2)) :=
    LinearEquiv.apply_symm_apply _ _
  rw [first p,first q]
  simp only [Prod.fst,Prod.snd]
  rw [QuarticNativeSecond.dot_split n 1,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  simp [QuarticFirstPolar.pairing,CubicGauge.dot,oneCube,add_assoc]
  rfl

theorem label_dot (side : ℕ) (p q : Label side) :
    CubicGauge.dot (labelCube side p) (labelCube side q) =
      CubicGauge.dot p.1 q.1 + (QuarticFirstPolar.pairing p.2.1 q.2.1 + QuarticFirstPolar.pairing p.2.2 q.2.2) := by
  let d := dataWidth side
  let n := posWidth side
  have first (a : Label side) :
      (splitCube d (n+n)) (labelCube side a) =
        (a.1,(splitCube n n).symm
          ((positionEquiv (firstWidth side)).symm a.2.1,(positionEquiv (firstWidth side)).symm a.2.2)) :=
    LinearEquiv.apply_symm_apply _ _
  change CubicGauge.dot (labelCube side p) (labelCube side q) = _
  refine (QuarticNativeSecond.dot_split d (n+n) (labelCube side p) (labelCube side q)).trans ?_
  rw [first p,first q]
  simp only [Prod.fst,Prod.snd]
  rw [QuarticNativeSecond.dot_split n n,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,native_dot,native_dot]

theorem first_form (x : Config) (fit : LabFits x) (p : Position x.2.1) :
    Coefficients x.2.1 (firstMask x (nativeCode x.2.1 p)) (firstRow (QuarticPrimaryLayout.pairingRow p)) := by
  refine ⟨(0,p,0),first_mask_exact x fit p,?_⟩
  intro y
  rw [label_dot]
  simp only [Prod.fst,Prod.snd]
  have swap : QuarticFirstPolar.pairing y.2.1 p = QuarticFirstPolar.pairing p y.2.1 := by
    simp [QuarticFirstPolar.pairing,QuarticFirstPolar.dot_swap,mul_comm]
  change _ = QuarticFirstPolar.pairing p y.2.1
  simp [CubicGauge.dot,QuarticFirstPolar.pairing,QuarticFirstPolar.dot_swap,mul_comm] at swap ⊢

theorem data_form (x : Config) (fit : LabFits x) (p : Data x.2.1) :
    Coefficients x.2.1 (vectorCode p) (dataRow (CubicGauge.dotLinear p)) := by
  refine ⟨(p,0,0),data_mask_exact x fit p,?_⟩
  intro y
  rw [label_dot]
  change CubicGauge.dot y.1 p + (QuarticFirstPolar.pairing y.2.1 0+QuarticFirstPolar.pairing y.2.2 0) =
    CubicGauge.dotLinear p y.1
  rw [CubicGauge.dotLinear_read]
  simp [CubicGauge.dot,QuarticFirstPolar.pairing,mul_comm]

end RSGPaper.QuarticNumericLocalForms

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

namespace RSGPaper.QuarticNumericEnumerations

open RSGRecognition
open ChartNumericInput
open EIGNumericRuntime
open EIGSiteChecks
open QuarticNumericLocalRows
open QuarticNumericNativeCorrect
open QuarticNumericNative
open QuarticNumericDirections
open QuarticNumericData
open QuarticCompilerSizes
open QuarticCanonicalProfiles
open QuarticChannelLayout
open QuarticVertexNumbers
open QuarticEffectiveLinearForms

theorem position_cube_codes (n : ℕ) :
    (QuarticEffectiveSteps.cubes n).map vectorCode = List.range (2^n) := by
  unfold QuarticEffectiveSteps.cubes
  rw [List.map_ofFn,← finRange_vals,List.finRange,List.map_ofFn]
  exact congrArg List.ofFn (funext bitsAt_correct)

theorem native_points (x : Config) (room : 2^posWidth x.2.1 ≤ x.1.length) :
    points x = (nativePositions x.2.1).map (nativeCode x.2.1) := by
  have fits : posWidth x.2.1 ≤ x.1.length := Nat.lt_two_pow_self.le.trans room
  unfold points nativePositions
  rw [position_width,cap_eq _ fits,boundedRange_eq _ room,List.map_map]
  rw [← position_cube_codes (posWidth x.2.1)]
  apply List.map_congr_left
  intro p _
  change vectorCode p = vectorCode ((layout x.2.1).position.symm ((layout x.2.1).position p))
  rw [LinearEquiv.symm_apply_apply]

theorem data_axes (x : Config) (room : Room x) :
    QuarticNumericLocalRows.dataIndices x = (List.finRange (dataWidth x.2.1)).map Fin.val := by
  rw [finRange_vals]
  unfold QuarticNumericLocalRows.dataIndices widthTokens coreWidth
  rw [List.length_take,Nat.min_eq_left (data_fit x room)]

theorem native_axes (x : Config) (room : Room x) :
    nativeIndices x = (List.finRange (firstWidth x.2.1)).map Fin.val := by
  unfold nativeIndices nativeTokens
  rw [native_width,List.length_take,Nat.min_eq_left (native_fit x room),finRange_vals]

theorem pair_map {A B C : Type} (xs : List A) (f : A → B) (g : A → C)
    (rel : B → C → Prop) (good : ∀ a ∈ xs, rel (f a) (g a)) :
    List.Forall₂ rel (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact .cons (good a List.mem_cons_self) (ih (fun b hb => good b (List.mem_cons_of_mem _ hb)))

theorem pair_append {A B : Type} {p : A → B → Prop} {as bs : List A} {cs ds : List B}
    (front : List.Forall₂ p as cs) (back : List.Forall₂ p bs ds) : List.Forall₂ p (as++bs) (cs++ds) := by
  induction front with
  | nil => exact back
  | cons h _ ih => exact .cons h ih

theorem paired_flatMap {A B C D : Type} {p : A → B → Prop} {q : C → D → Prop}
    {as : List A} {bs : List B} (pairs : List.Forall₂ p as bs) (f : A → List C) (g : B → List D)
    (each : ∀ a b, p a b → List.Forall₂ q (f a) (g b)) :
    List.Forall₂ q (as.flatMap f) (bs.flatMap g) := by
  induction pairs with
  | nil => exact .nil
  | cons h _ ih => exact pair_append (each _ _ h) ih

theorem selected_pair {A B C D : Type} {P : A → Prop} (items : List A) (code : A → B)
    (test : B → Bool) (checks : ∀ a, test (code a)=true ↔ P a)
    (checked : A → Bool) (checked_ok : ∀ a, checked a=true ↔ P a)
    (raw : B → C) (emit : (i : A) → P i → D) (rel : C → D → Prop)
    (valid : ∀ x h, rel (raw (code x)) (emit x h)) :
    List.Forall₂ rel (((items.map code).filter test).map raw)
      (QuarticGuardEntries.selected items checked checked_ok emit) := by
  unfold QuarticGuardEntries.selected
  induction items with
  | nil => exact .nil
  | cons a items ih =>
    cases h : test (code a)
    · have no : checked a ≠ true := fun yes => by simpa [h] using (checks a).mpr ((checked_ok a).mp yes)
      simp only [List.map_cons,List.filter_cons,List.filterMap_cons,h,if_false,dif_neg no]
      exact ih
    · have ok := (checks a).mp h
      have yes := (checked_ok a).mpr ok
      simp only [List.map_cons,List.filter_cons,List.filterMap_cons,h,if_true,dif_pos yes]
      exact .cons (valid a _) ih

theorem product_codes {A B C D : Type} (xs : List A) (ys : List B) (f : A → C) (g : B → D) :
    ((xs.map f).product (ys.map g)) =
      (QuarticGuardEntries.pairs xs ys).map fun a => (f a.1,g a.2) := by
  unfold List.product QuarticGuardEntries.pairs
  rw [List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  simp only [List.map_map,Function.comp_def]

end RSGPaper.QuarticNumericEnumerations

end

section

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace RSGPaper.QuarticNumericDirectionsCorrect

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericNative
open QuarticNumericLayout
open QuarticNumericCoordinates
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticEffectiveDirections
open QuarticCanonicalProfiles
open QuarticNumericField

theorem field_fit (fuel : Word) (side : ℕ) (room : FieldRoom fuel side) :
    fieldSize side ≤ fuel.length := Nat.lt_two_pow_self.le.trans room

theorem padded_code (fuel : Word) {side : ℕ} (room : dataWidth side ≤ fuel.length)
    (a : QuarticLiteralDirection.Data side) :
    vectorCode (padded a) = vectorCode a := by
  unfold padded
  rw [← splice_correct _ room,splice,vectorCode_zero,mul_zero,zero_add]

theorem join_blocks (fuel : Word) (side : ℕ) (room : FieldRoom fuel side)
    (a b c : Cube (fieldWidth (dataWidth side))) :
    vectorCode ((QuarticNativeSecond.blocks (dataWidth side)).symm (a,b,c)) =
      splice fuel (fieldSize side) (vectorCode a) (splice fuel (fieldSize side) (vectorCode b) (vectorCode c)) := by
  have fit := field_fit fuel side room
  rw [field_width] at fit ⊢
  rw [splice_correct _ fit,splice_correct _ fit]
  rfl

end RSGPaper.QuarticNumericDirectionsCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace RSGPaper.QuarticNumericBasicGuardCorrect

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open EIGSiteChecks
open CubicGauge
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericNativeCorrect
open QuarticNumericDirectionsCorrect
open QuarticNumericLocalForms
open QuarticNumericEnumerations
open QuarticNumericLocalRows
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticGuardTable
open QuarticGuardEntries
open QuarticCanonicalProfiles
open QuarticChannelLayout
open QuarticGraphSteps (Channel)
open QuarticLiteralDirection (Data Position)

private theorem pair_basis {n : ℕ} (i : Fin n) : EIGLinearSystem.basis i = e i := by
  ext j
  by_cases h : j=i
  · simp [EIGLinearSystem.basis,e,indicator,h]
  · simp [EIGLinearSystem.basis,e,indicator,h,Pi.single_eq_of_ne h]

theorem data_unit (x : Config) (room : Room x) (i : Fin (dataWidth x.2.1)) :
    unit x i.val = vectorCode (e i) := by
  rw [← pair_basis]
  exact unit_exact x (data_fit x room) i

theorem data_lift (fuel : Word) (s : ℕ) (room : FieldRoom fuel s) (fit : Room (config fuel s)) (p : Data s) :
    nativeCode s (QuarticProjectedData.lift s p) = vectorCode p := by
  let w := (QuarticNativeSecond.blocks (dataWidth s)).symm
    (QuarticEffectiveDirections.padded p,0,0)
  have represented := assemble_exact (config fuel s) fit ((w,0,0) : Position s)
  change assemble (config fuel s) (vectorCode w) (vectorCode (0 : QuarticLiteralDirection.U s)) false =
    nativeCode s (QuarticProjectedData.lift s p) at represented
  rw [vectorCode_zero,assemble,splice,splice] at represented
  simp only [Bool.toNat,mul_zero,zero_add,add_zero] at represented
  rw [← represented]
  unfold w
  have added := join_blocks fuel s room (QuarticEffectiveDirections.padded p) 0 0
  rw [vectorCode_zero, padded_code fuel (side := s) (data_fit _ fit) p] at added
  rw [added]
  simp [splice]

variable {x : Config}
variable {cs : List (Clause x.2.1)} {j : Channel} {copy : Bool}

theorem first_scalar (fit : LabFits x) (p : Position x.2.1) :
    EncodesEntry (firstScalar x (nativeCode x.2.1 p))
      (entry (Request.firstScalar (clauses := cs) (channel := j) (copy := copy) p)) := by
  let room := position_fit x fit
  refine ⟨rfl,first_form x fit p,?_⟩
  change pairing x (nativeCode x.2.1 p) (firstProfile x (nativeCode x.2.1 p)) = _
  rw [first_profile_exact x room]
  exact pairing_exact x room p _

theorem scalar_first_list (fit : LabFits x) (room : 2^posWidth x.2.1 ≤ x.1.length) :
    List.Forall₂ EncodesEntry ((points x).map (firstScalar x)) (QuarticGuardQuadraticEntries.firstScalar cs j copy) := by
  rw [native_points x room,List.map_map,QuarticGuardQuadraticEntries.firstScalar]
  exact pair_map _ _ _ _ (fun p _ => first_scalar fit p)

theorem single_data (fit : LabFits x) (p : Position x.2.1) (i : Fin (dataWidth x.2.1)) (h : QuarticProjectedData.read x.2.1 p=0) :
    EncodesEntry (singleData x (nativeCode x.2.1 p) i.val)
      (entry (Request.outsideData (clauses := cs) (channel := j) (copy := copy) p h i)) := by
  refine ⟨rfl,?_,rfl⟩
  have row : CubicGauge.dotLinear (e i) = LinearMap.proj i := by
    apply DFunLike.ext
    intro u
    rw [CubicGauge.dotLinear_read,QuarticDataTensor.dot_basis]
    rfl
  change Coefficients x.2.1 (unit x i.val) (dataRow (LinearMap.proj i))
  rw [data_unit x (position_fit x fit),← row]
  exact data_form x fit (e i)

theorem within_group (fuel : Word) (s : ℕ) (field : FieldRoom fuel s)
    (fit : LabFits (config fuel s)) {cs : List (Clause s)} {j : Channel} {copy : Bool}
    (i k : Fin (dataWidth s)) (h : QuarticLiteralDirection.group s i=QuarticLiteralDirection.group s k) :
    EncodesEntry (withinGroup (config fuel s) i.val k.val)
      (entry (Request.withinGroup (clauses := cs) (channel := j) (copy := copy) i k h)) := by
  let x := config fuel s
  have room := position_fit x fit
  have support : (withinGroup x i.val k.val).1 = nativeCode s (QuarticProjectedData.lift s (e k)) := by
    change unit x k.val = _
    rw [data_lift fuel s field room]
    exact data_unit x room k
  refine ⟨support,?_,rfl⟩
  have row : CubicGauge.dotLinear (e i) = LinearMap.proj i := by
    apply DFunLike.ext
    intro u
    rw [CubicGauge.dotLinear_read,QuarticDataTensor.dot_basis]
    rfl
  change Coefficients s (unit x i.val) (dataRow (LinearMap.proj i))
  have packed : unit x i.val = vectorCode (e i) := data_unit x room i
  rw [packed,← row]
  exact data_form x fit (e i)

theorem mixed_data (fuel : Word) (s : ℕ) (field : FieldRoom fuel s)
    (fit : LabFits (config fuel s)) {cs : List (Clause s)} {j : Channel} {copy : Bool}
    (i k : Fin (dataWidth s)) (h : i≠k) :
    EncodesEntry (mixedData (config fuel s) i.val k.val)
      (entry (Request.mixedData (clauses := cs) (channel := j) (copy := copy) i k h)) := by
  let x := config fuel s
  have room := position_fit x fit
  have packed : (unit x i.val ^^^ unit x k.val) = vectorCode (e i+e k) := by
    have left : unit x i.val = vectorCode (e i) := data_unit x room i
    have right : unit x k.val = vectorCode (e k) := data_unit x room k
    rw [left,right,vectorCode_add]
  refine ⟨?_,?_,rfl⟩
  · change (unit x i.val ^^^ unit x k.val) = nativeCode s (QuarticProjectedData.lift s (e i+e k))
    rw [packed,data_lift fuel s field room]
  · change Coefficients s (unit x i.val ^^^ unit x k.val) (dataRow (CubicGauge.dotLinear (e i+e k)))
    rw [packed]
    exact data_form x fit _

end RSGPaper.QuarticNumericBasicGuardCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2150000

namespace RSGPaper.QuarticNumericAxisCorrect

open RSGRecognition
open BooleanMonomials
open CubicGauge
open ChartNumericInput
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericCoordinates
open QuarticNumericNative
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticDirectionSpan
open QuarticFirstGuardRows
open QuarticFirstCorrection (uAxis vAxis wAxis)
open QuarticLiteralDirection (U)

def axis (m : ℕ) : Output m → QuarticDirectionSpan.Position m
  | .u i => uAxis i
  | .v i => vAxis i
  | .w => wAxis m

def ord (m : ℕ) : Output m → ℕ
  | .u i => i.val
  | .v i => m+i.val
  | .w => 2*m

theorem unit_as_power (x : Config) {n : ℕ} (room : n ≤ x.1.length) (i : Fin n) :
    vectorCode (e i) = 2^i.val := by
  have same : e i = EIGLinearSystem.basis i := by
    funext k
    by_cases h : k=i
    · simp [e,indicator,EIGLinearSystem.basis,h]
    · simp [e,indicator,EIGLinearSystem.basis,h,Pi.single_eq_of_ne h]
  rw [same,← unit_exact x room,unit,cap_eq _ (i.isLt.le.trans room)]

theorem axis_code (x : Config) (room : Room x) (o : Output (firstWidth x.2.1)) :
    nativeCode x.2.1 (axis _ o) = unit x (ord _ o) := by
  let m := firstWidth x.2.1
  have fit : m ≤ x.1.length := native_fit x room
  have both : 2*m ≤ x.1.length := by
    change positionWidth m ≤ x.1.length at room
    unfold positionWidth at room
    omega
  rcases o with i|i|_
  · change nativeCode x.2.1 (e i,0,0) = cap x.1 i.val
    rw [native_low x room,unit_as_power x fit,cap_eq _ (i.isLt.le.trans fit)]
  · change nativeCode x.2.1 (0,e i,0) = cap x.1 (m+i.val)
    have assembled := assemble_exact x room ((0,e i,0) : QuarticLiteralDirection.Position x.2.1)
    change assemble x (vectorCode (0 : U x.2.1)) (vectorCode (e i)) false = _ at assembled
    rw [← assembled,assemble,native_width,unit_as_power x fit,vectorCode_zero]
    change splice x.1 m 0 (splice x.1 m (2^i.val) 0) = cap x.1 (m+i.val)
    have enough : m+i.val ≤ x.1.length := by have := i.isLt; omega
    simp only [splice,cap_eq _ fit,cap_eq _ enough,mul_zero,zero_add,add_zero,pow_add]
  · change nativeCode x.2.1 (0,0,1) = cap x.1 (2*m)
    have assembled := assemble_exact x room ((0,0,1) : QuarticLiteralDirection.Position x.2.1)
    change assemble x (vectorCode (0 : U x.2.1)) (vectorCode (0 : U x.2.1)) true = _ at assembled
    rw [← assembled,assemble,native_width,vectorCode_zero]
    change splice x.1 m 0 (splice x.1 m 0 1) = cap x.1 (2*m)
    simp only [splice,cap_eq _ fit,cap_eq _ both,mul_one,add_zero]
    change (2:ℕ)^m * 2^m = 2^(2*m)
    exact (pow_add (2:ℕ) m m).symm.trans (congrArg ((2:ℕ)^·) (by omega))

end RSGPaper.QuarticNumericAxisCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2150000

namespace RSGPaper.QuarticNumericBasicGuardLists

open RSGRecognition
open ChartNumericInput
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericNativeCorrect
open QuarticNumericDirectionsCorrect
open QuarticNumericLocalForms
open QuarticNumericBasicGuardCorrect
open QuarticNumericEnumerations
open QuarticNumericLocalRows
open QuarticGuardTable
open QuarticGuardEntries
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGraphSteps
open QuarticLiteralDirection (Position)

variable {x : Config}
variable {cs : List (Clause x.2.1)} {j : Channel} {copy : Bool}

theorem outside_list (fit : LabFits x) (room : 2^posWidth x.2.1 ≤ x.1.length) :
    List.Forall₂ EncodesEntry (QuarticNumericGuards.outside x) (QuarticGuardDataEntries.outside cs j copy) := by
  let r := position_fit x fit
  let list := QuarticEffectiveLinearForms.nativePositions x.2.1
  let Test (a : Position x.2.1) : Prop := QuarticProjectedData.read x.2.1 a=0
  let choose (a : Position x.2.1) (h : Test a) : {a // Test a} := ⟨a,h⟩
  let pred (a : Position x.2.1) : Bool := decide (vectorCode (QuarticProjectedData.read x.2.1 a)=0)
  have exactPred (a : Position x.2.1) : pred a=true ↔ Test a := by
    simp [pred,Test,QuarticEffectiveSteps.zero_code]
  have filter : List.Forall₂ (fun a (b : {a // Test a}) => a=nativeCode x.2.1 b.1)
      ((points x).filter (fun a => decide (dataPart x a=0)))
      (selected list pred exactPred choose) := by
    let test : ℕ → Bool := fun a => decide (dataPart x a=0)
    have checks (a : Position x.2.1) : test (nativeCode x.2.1 a)=true ↔ Test a := by
      change decide (dataPart x (nativeCode x.2.1 a)=0)=true ↔ Test a
      rw [data_exact x r]
      exact exactPred a
    have paired := selected_pair list (nativeCode x.2.1) test checks pred exactPred id choose
      (fun a b => a=nativeCode x.2.1 b.1) (fun _ _ => rfl)
    rw [native_points x room]
    simpa only [List.map_id] using paired
  unfold QuarticNumericGuards.outside QuarticGuardDataEntries.outside
  apply paired_flatMap filter
  intro a b same
  rw [same,data_axes x r,List.map_map]
  exact pair_map _ _ _ _ (fun i _ => single_data fit b.1 i b.2)

theorem within_list (fuel : Word) (s : ℕ) (field : FieldRoom fuel s) (fit : LabFits (config fuel s))
    {cs : List (Clause s)} {j : Channel} {copy : Bool} :
    List.Forall₂ EncodesEntry (QuarticNumericGuards.within (config fuel s)) (QuarticGuardDataEntries.within cs j copy) := by
  let cfg := config fuel s
  let axes := List.finRange (dataWidth s)
  let arg (p : Fin (dataWidth s) × Fin (dataWidth s)) : ℕ × ℕ := (p.1.val,p.2.val)
  unfold QuarticNumericGuards.within QuarticNumericGuards.filterEntries QuarticGuardDataEntries.within
  have exactAxes : QuarticNumericLocalRows.dataIndices (config fuel s) = axes.map Fin.val :=
    data_axes cfg (position_fit cfg fit)
  dsimp only
  rw [exactAxes,product_codes]
  apply selected_pair (QuarticGuardEntries.pairs axes axes) arg
  · intro v
    change decide (QuarticNumericData.group s v.1.val=QuarticNumericData.group s v.2.val)=true ↔ _
    rw [decide_eq_true_eq,QuarticNumericDataCorrect.group_coord,QuarticNumericDataCorrect.group_coord,Fin.val_inj]
  · intro p h
    exact within_group fuel s field fit p.1 p.2 h

theorem mixed_list (fuel : Word) (s : ℕ) (field : FieldRoom fuel s) (fit : LabFits (config fuel s))
    {cs : List (Clause s)} {j : Channel} {copy : Bool} :
    List.Forall₂ EncodesEntry (QuarticNumericGuards.mixed (config fuel s)) (QuarticGuardDataEntries.mixed cs j copy) := by
  let cfg := config fuel s
  let axes := List.finRange (dataWidth s)
  let arg (p : Fin (dataWidth s) × Fin (dataWidth s)) : ℕ × ℕ := (p.1.val,p.2.val)
  unfold QuarticNumericGuards.mixed QuarticNumericGuards.filterEntries QuarticGuardDataEntries.mixed
  have exactAxes : QuarticNumericLocalRows.dataIndices (config fuel s) = axes.map Fin.val :=
    data_axes cfg (position_fit cfg fit)
  dsimp only
  rw [exactAxes,product_codes]
  apply selected_pair (QuarticGuardEntries.pairs axes axes) arg
  · intro v
    simp [arg,Fin.val_inj]
  · intro p h
    exact mixed_data fuel s field fit p.1 p.2 h

end RSGPaper.QuarticNumericBasicGuardLists

end

section

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace RSGPaper.QuarticNumericSecondCouplerCorrect

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericDirectionsCorrect
open QuarticNumericNative
open QuarticNumericCouplers
open QuarticNumericLocalForms
open QuarticNumericEnumerations
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGuardEntries
open QuarticGraphSteps (Channel)
open QuarticLiteralDirection (Data Position U)

theorem native_add (s : ℕ) (p q : Position s) :
    nativeCode s (p+q) = (nativeCode s p ^^^ nativeCode s q) := by
  unfold nativeCode
  rw [map_add,vectorCode_add]

end RSGPaper.QuarticNumericSecondCouplerCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace RSGPaper.QuarticNumericQuadraticRowsCorrect

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open CubicGauge
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericNative
open QuarticNumericLocalRows
open QuarticNumericLocalForms
open QuarticNumericAxisCorrect
open QuarticNumericDirectionsCorrect
open QuarticNumericSecondCouplerCorrect
open QuarticNumericEnumerations
open QuarticNumericLayout
open QuarticNumericCouplers (fromProfile)
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGuardEntries
open QuarticDirectionSpan
open QuarticFirstGuardRows
open QuarticFirstCorrection (uAxis vAxis wAxis)
open QuarticGraphSteps (Channel)

variable {x : Config} {cs : List (Clause x.2.1)} {j : Channel} {copy : Bool}

theorem first_pair (fit : LabFits x) (a b : Fin (firstWidth x.2.1)) (ne : a≠b) :
    EncodesEntry (firstPair x a.val b.val)
      (entry (Request.firstPair (clauses := cs) (channel := j) (copy := copy) a b ne)) := by
  let room := position_fit x fit
  let source : QuarticLiteralDirection.Position x.2.1 := uAxis a+uAxis b
  let read : QuarticLiteralDirection.Position x.2.1 := vAxis a+vAxis b
  let code := unit x a.val ^^^ unit x b.val
  have pCode : code = nativeCode x.2.1 source := by
    have left : nativeCode x.2.1 (uAxis a) = unit x a.val := axis_code x room (.u a)
    have right : nativeCode x.2.1 (uAxis b) = unit x b.val := axis_code x room (.u b)
    exact (congrArg₂ Nat.xor left.symm right.symm).trans (native_add _ (uAxis a) (uAxis b)).symm
  have upperCode : splice x.1 (nativeSize x.2.1) 0 code = nativeCode x.2.1 read := by
    have joined := assemble_exact x room read
    change assemble x (vectorCode (0 : QuarticLiteralDirection.U x.2.1)) (vectorCode (e a+e b)) false =
      nativeCode x.2.1 read at joined
    have d : vectorCode (e a+e b) = code := by
      rw [← native_low x room (e a+e b)]
      exact pCode.symm
    rw [vectorCode_zero,d,assemble] at joined
    simpa [splice] using joined
  refine ⟨pCode,?_,?_⟩
  · change Coefficients x.2.1 (firstMask x (splice x.1 (nativeSize x.2.1) 0 code))
     (firstRow (QuarticPrimaryLayout.pairingRow read))
    rw [upperCode]
    exact first_form x fit read
  · change pairing x (splice x.1 (nativeSize x.2.1) 0 code) (firstProfile x code) =
      EIGSiteChecks.toBool (QuarticFirstPolar.pairing read (QuarticLiteralDirection.firstProfile x.2.1 source))
    rw [upperCode,pCode,first_profile_exact x room,pairing_exact x room]

end RSGPaper.QuarticNumericQuadraticRowsCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2350000

namespace RSGPaper.QuarticNumericQuadraticLists

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open EIGNumericRuntime
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericNativeCorrect
open QuarticNumericLocalForms
open QuarticNumericEnumerations
open QuarticNumericLocalRows
open QuarticNumericGuards
open QuarticNumericAxisCorrect
open QuarticNumericQuadraticRowsCorrect
open QuarticNumericClauseRowsCorrect
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGuardEntries
open QuarticEffectiveLinearForms
open QuarticEffectiveGuardTests
open QuarticFirstGuardRows
open QuarticGuardQuadraticEntries
open QuarticGraphSteps (Channel)
open QuarticLiteralDirection (Position)

variable {x : Config}

theorem first_pairs (fit : LabFits x) (cs : List (Clause x.2.1)) (j : Channel) (copy : Bool) :
    List.Forall₂ EncodesEntry (firstPairs x) (QuarticGuardQuadraticEntries.firstPair cs j copy) := by
  unfold firstPairs filterEntries QuarticGuardQuadraticEntries.firstPair
  dsimp only
  rw [native_axes x (position_fit x fit),product_codes]
  apply selected_pair (P := fun p : Fin (firstWidth x.2.1) × Fin (firstWidth x.2.1) => p.1 ≠ p.2)
  · intro p
    simp only [Bool.not_eq_true',decide_eq_false_iff_not]
    exact not_congr Fin.val_inj
  · intro p h
    exact first_pair fit p.1 p.2 h

end RSGPaper.QuarticNumericQuadraticLists

end

section

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4200

namespace RSGPaper.QuarticNumericGuardsExact

open RSGRecognition
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericLocalForms
open QuarticNumericEnumerations
open QuarticNumericGuards
open QuarticNumericClauseInput
open QuarticNumericSATCorrect
open QuarticNumericBasicGuardCorrect
open QuarticNumericBasicGuardLists
open QuarticNumericQuadraticLists
open QuarticNumericClauseRowsCorrect
open QuarticNumericAuxClauseLists
open QuarticNumericStepScheduleExact
open QuarticGraphSteps (Channel)
open QuarticNumericSAT (RawGuardClause)

theorem matched_guards_proved (fuel : Word) (s : ℕ) (field : FieldRoom fuel s)
    (fit : LabFits (config fuel s)) (native : 2^posWidth s ≤ fuel.length)
    (dataRoom : 2^dataWidth s ≤ fuel.length) (model : 2^(s+1) ≤ fuel.length)
    (positive : 0 < s) (data : List RawGuardClause) (valid : ∀ c ∈ data, ValidClause s c)
    (firstAgree : ∀ (j : Channel) (copy : Bool), List.Forall₂ EncodesEntry
      (firstUnits (config fuel s))
      (QuarticGuardQuadraticEntries.firstUnit (data.map (QuarticNumericSATCorrect.decode s)) j copy))
    (secondAgree : ∀ (j : Channel) (copy : Bool), List.Forall₂ EncodesEntry
      (secondUnits (config fuel s))
      (QuarticGuardQuadraticEntries.secondUnit (data.map (QuarticNumericSATCorrect.decode s)) j copy)) :
    GuardAgreement fuel s data := by
  intro j copy
  let x := config fuel s
  let cs := data.map (QuarticNumericSATCorrect.decode s)
  let ops := QuarticEffectiveGraph.operations s
  have row₁ := scalar_first_list (cs := cs) (j := j) (copy := copy) fit native
  have row₂ := second_scalars fuel s field fit native cs j copy ops.second ops.second_correct
  have row₃ := firstAgree j copy
  have row₄ := first_pairs fit cs j copy
  have row₅ := secondAgree j copy
  have row₆ := outside_list (cs := cs) (j := j) (copy := copy) fit native
  have row₇ := within_list fuel s field fit (cs := cs) (j := j) (copy := copy)
  have row₈ := mixed_list fuel s field fit (cs := cs) (j := j) (copy := copy)
  have row₉ := QuarticNumericTripleLists.fixed fuel s field model fit cs j copy
  have quadratic := quadratic_list fuel s field fit native positive data valid ops j
  have auxiliary := auxiliary_list fuel s field fit dataRoom model positive data valid ops j
  cases copy with
  | false =>
    simp only [allEntries,Bool.false_eq_true,if_false,shared,clauseRows,
      QuarticEffectiveGuards.entries,QuarticEffectiveGuards.sections,
      List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
    exact pair_append row₁ (pair_append row₂ (pair_append row₃ (pair_append row₄
      (pair_append row₅ (pair_append row₆ (pair_append row₇
        (pair_append row₈ (pair_append row₉ (pair_append quadratic auxiliary)))))))))
  | true =>
    simp only [allEntries,if_true,shared,QuarticEffectiveGuards.entries,
      QuarticEffectiveGuards.sections,List.flatten_cons,List.flatten_nil,
      QuarticGuardClauseEntries.quadratic,QuarticGuardClauseEntries.auxiliary,
      Bool.true_eq_false,dite_false,List.append_nil,List.append_assoc]
    exact pair_append row₁ (pair_append row₂ (pair_append row₃ (pair_append row₄
      (pair_append row₅ (pair_append row₆ (pair_append row₇ (pair_append row₈ row₉)))))))

end RSGPaper.QuarticNumericGuardsExact

end

theorem solution :
∀ (fuel : RSGRecognition.Word) (s : ℕ),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    RSGPaper.QuarticNumericLocalForms.LabFits (RSGPaper.QuarticNumericDirections.config fuel s) →
      2 ^ RSGPaper.QuarticCanonicalProfiles.posWidth s ≤ List.length fuel →
        2 ^ RSGPaper.QuarticChannelLayout.dataWidth s ≤ List.length fuel →
          2 ^ (s + 1) ≤ List.length fuel →
            0 < s →
              ∀ (data : List RSGPaper.QuarticNumericSAT.RawGuardClause),
                (∀ c ∈ data, RSGPaper.QuarticNumericClauseInput.ValidClause s c) →
                  (∀ (j : RSGPaper.QuarticGraphSteps.Channel) (copy : Bool),
                      List.Forall₂ RSGPaper.QuarticNumericLocalForms.EncodesEntry
                        (RSGPaper.QuarticNumericGuards.firstUnits (RSGPaper.QuarticNumericDirections.config fuel s))
                        (RSGPaper.QuarticGuardQuadraticEntries.firstUnit
                          (List.map (RSGPaper.QuarticNumericSATCorrect.decode s) data) j copy)) →
                    (∀ (j : RSGPaper.QuarticGraphSteps.Channel) (copy : Bool),
                        List.Forall₂ RSGPaper.QuarticNumericLocalForms.EncodesEntry
                          (RSGPaper.QuarticNumericGuards.secondUnits (RSGPaper.QuarticNumericDirections.config fuel s))
                          (RSGPaper.QuarticGuardQuadraticEntries.secondUnit
                            (List.map (RSGPaper.QuarticNumericSATCorrect.decode s) data) j copy)) →
                      RSGPaper.QuarticNumericStepScheduleExact.GuardAgreement fuel s data := by
  exact RSGPaper.QuarticNumericGuardsExact.matched_guards_proved
#print axioms solution
