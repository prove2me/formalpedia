-- Prove2me | solution 1 for RSGPaper.QuarticNumericTripleCorrect.triple_exact
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:28:51.834718+00:00
-- url     : https://prove2.me/submissions/34a7b9d6-7d9a-40fd-9e69-f45aa0a3ca7a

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
@[simp] theorem toBool_zero : toBool 0 = false := rfl
@[simp] theorem toBool_one : toBool 1 = true := rfl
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
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticBinaryField

/-! The word algorithms and quotient arithmetic are adapted from
`GapCVP.Core.EffectiveBinaryField` and `GapCVP.BinaryFieldInverseAlgebra`. -/

open scoped BigOperators
open Polynomial

end RSGPaper.QuarticBinaryField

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
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.QuarticSliceCoefficients

attribute [local semireducible] index

open BooleanMonomials
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticFieldCoordinates

variable {side : ℕ}

theorem index_is_effective (side : ℕ) : index side = QuarticFiniteIndex.dataIndex side := rfl



end RSGPaper.QuarticSliceCoefficients

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticTripleGuard

open BooleanMonomials
open CubicGauge

variable {k : ℕ}

theorem triple_coeff_read (c : Coefficients k) {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (S : Finset (Fin k)) :
    tripleCoefficients c i j l S =
      if i ∉ S ∧ j ∉ S ∧ l ∉ S then c (insert l (insert j (insert i S))) else 0 := by
  classical
  by_cases im : i ∈ S
  · simp [tripleCoefficients,derivative,im]
  · by_cases jm : j ∈ S
    · simp [tripleCoefficients,derivative,im,jm]
    · by_cases lm : l ∈ S
      · simp [tripleCoefficients,derivative,im,jm,lm,Ne.symm ij]
      · simp [tripleCoefficients,derivative,im,jm,lm,Ne.symm ij,Ne.symm il,Ne.symm jl]

end RSGPaper.QuarticTripleGuard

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

theorem dot_blocks (data : ℕ) (x y : Cube (nativeWidth data)) :
    CubicGauge.dot x y = CubicGauge.dot (blocks data x).1 (blocks data y).1 +
      (CubicGauge.dot (blocks data x).2.1 (blocks data y).2.1 +
        CubicGauge.dot (blocks data x).2.2 (blocks data y).2.2) := by
  rw [dot_split (width data) (width data+width data),dot_split (width data) (width data)]
  rfl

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

theorem blocks_first_read (data : ℕ) (u : Cube (nativeWidth data)) (i : Fin (fieldWidth data)) :
    (blocks data u).1 i = u (i.castAdd (fieldWidth data+fieldWidth data)) := rfl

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

theorem lift_at (side : ℕ) (x : Data side) : read side (lift side x) = x := by
  funext i
  rw [read_at]
  let u := (blocks (dataWidth side)).symm ((splitCube (dataWidth side) (dataWidth side+3)).symm (x,0),0,0)
  change u ((layout side).dataInput i) = x i
  have address : (layout side).dataInput i =
      (i.castAdd (dataWidth side+3)).castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side)) :=
    Fin.ext rfl
  rw [address]
  calc
    _ = (blocks (dataWidth side) u).1 (i.castAdd (dataWidth side+3)) :=
      (blocks_first_read _ _ _).symm
    _ = _ := by
      simp [u,splitCube]

end RSGPaper.QuarticProjectedData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticFixedRows

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticProjectedData
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticFreeEntries
open QuarticTripleRows

variable {side : ℕ}

theorem triple_high (i j l : Fin (dataWidth side)) : (triple side i j l).2.2 = 1 := by
  change (0 : Bit)+1 = 1
  exact zero_add 1

theorem triple_read (i j l : Fin (dataWidth side)) : read side (triple side i j l) = e i+e j+e l := by
  unfold triple
  rw [map_add,lift_at,show read side (0,0,1) = 0 from rfl,add_zero]

end RSGPaper.QuarticFixedRows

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

def unpack (d x : ℕ) : QuarticBinaryField.Word d := fun i => x.testBit i.val

theorem read_pack {d : ℕ} (x : QuarticBinaryField.Word d) : unpack d (pack x) = x :=
  funext fun i => number_testBit _ x i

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

private theorem fold_xor (xs : List Bool) (s : Bool) :
    xs.foldl (fun a b => a ^^ b) s = (s ^^ xorSum xs) := by
  induction xs generalizing s with
  | nil => cases s <;> rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    have step : xorSum (x::xs) = (x ^^ xorSum xs) := by
      unfold xorSum at *
      rw [List.foldl_cons]
      simpa only [Bool.false_xor] using ih x
    rw [step]
    cases s <;> cases x <;> cases xorSum xs <;> rfl

theorem multiplyBit_correct (w : Width) (a b : ℕ) (k : Fin (2*w.length)) :
    multiplyBit w a b k.val = QuarticBinaryField.multiplyWords (unpack w.length a) (unpack w.length b) k := by
  unfold multiplyBit QuarticBinaryField.multiplyWords
  rw [indices,← finRange_vals,List.map_map]
  have inner (i : Fin w.length) (init : Bool) :
      (List.finRange w.length).foldl
          (fun acc j => if i.val+j.val=k.val then acc ^^ (a.testBit i.val && b.testBit j.val) else acc) init =
        (init ^^ xorSum ((indices w).map
          (fun j => decide (i.val+j=k.val) && a.testBit i.val && b.testBit j))) := by
    rw [← fold_xor,indices,← finRange_vals,List.map_map,List.foldl_map]
    congr 1
    funext acc j
    dsimp
    by_cases hit : i.val+j.val=k.val <;> simp [hit]
  rw [xorSum,List.foldl_map]
  congr 1
  funext init i
  simpa only [indices,← finRange_vals,Function.comp_def,unpack] using (inner i init).symm

theorem product_correct (w : Width) (a b : ℕ) :
    product w a b = pack (QuarticBinaryField.multiplyWords (unpack w.length a) (unpack w.length b)) := by
  unfold product indices doubleWidth
  rw [List.length_append,← two_mul,index_map]
  simp only [multiplyBit_correct,pack_list]

attribute [local irreducible] product monic

theorem monic_correct (w : Width) (p : QuarticBinaryField.Word w.length) (positive : 0 < w.length) :
    monic w (pack p) = pack (QuarticBinaryField.monicWord p) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [monic,powerOfTwo_value,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases lower : i < w.length
  · have below : i < 2*w.length := by omega
    have read := number_testBit (2*w.length) (QuarticBinaryField.monicWord p) ⟨i,below⟩
    have coefficient := number_testBit w.length p ⟨i,lower⟩
    change (pack (QuarticBinaryField.monicWord p)).testBit i = _ at read
    change (pack p).testBit i = _ at coefficient
    rw [read,coefficient]
    have different : i ≠ w.length := by omega
    simp [QuarticBinaryField.monicWord,lower,different,Ne.symm different]
  · have vanish := Nat.testBit_lt_two_pow
      ((EIGBinaryAddress.number_lt w.length p).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_of_not_gt lower)))
    change (pack p).testBit i = false at vanish
    rw [vanish]
    by_cases below : i < 2*w.length
    · have read := number_testBit (2*w.length) (QuarticBinaryField.monicWord p) ⟨i,below⟩
      change (pack (QuarticBinaryField.monicWord p)).testBit i = _ at read
      rw [read]
      simp [QuarticBinaryField.monicWord,lower,eq_comm]
    · have top := Nat.testBit_lt_two_pow
        ((EIGBinaryAddress.number_lt (2*w.length) (QuarticBinaryField.monicWord p)).trans_le
          (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_of_not_gt below)))
      change (pack (QuarticBinaryField.monicWord p)).testBit i = false at top
      rw [top]
      have different : i ≠ w.length := by omega
      simp [different,Ne.symm different]

private theorem range_doubled (n : ℕ) :
    (List.range n).flatMap (fun i => [2*i,1+2*i]) = List.range (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih]
    have size : 2*(n+1) = 2*n+1+1 := by omega
    rw [size,List.range_succ,List.range_succ,List.append_assoc]
    simp [Nat.add_comm]

theorem allWords_codes (d : ℕ) :
    (QuarticBinaryField.allWords d).map pack = List.range (2^d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [QuarticBinaryField.allWords,List.map_flatMap]
    have pair (p : QuarticBinaryField.Word d) :
        ([Fin.cases false p,Fin.cases true p].map pack) = [2*pack p,1+2*pack p] := by
      simp only [List.map_cons,List.map_nil,pack,EIGBinaryAddress.number,Fin.cases_zero,Fin.cases_succ]
      simp [Bool.toNat]
    simp only [pair]
    calc
      _ = ((QuarticBinaryField.allWords d).map pack).flatMap (fun i => [2*i,1+2*i]) :=
        (List.flatMap_map pack (fun i => [2*i,1+2*i]) (QuarticBinaryField.allWords d)).symm
      _ = _ := by rw [ih,range_doubled,pow_succ,Nat.mul_comm]

theorem noFactors_correct (w : Width) (p : QuarticBinaryField.Word w.length) (positive : 0 < w.length) :
    noFactors w (List.range (2^w.length)) (pack p) = QuarticBinaryField.noProperFactors w.length p := by
  rw [← allWords_codes]
  unfold noFactors QuarticBinaryField.noProperFactors
  simp only [List.all_map,Function.comp_def]
  congr 1
  funext a
  congr 1
  funext b
  rw [product_correct,read_pack,read_pack,monic_correct _ _ positive]
  have injective := EIGBinaryAddress.number_injective (2*w.length)
  by_cases same : QuarticBinaryField.multiplyWords a b = QuarticBinaryField.monicWord p
  · simp [same]
  · have unequal : pack (QuarticBinaryField.multiplyWords a b) ≠ pack (QuarticBinaryField.monicWord p) :=
      fun eq => same (injective eq)
    simp [same,unequal]

theorem modulus_correct (fuel : Word) (w : Width) (positive : 0 < w.length) (room : 2^w.length ≤ fuel.length) :
    modulus fuel w = pack (QuarticBinaryField.irreducibleWord w.length) := by
  have candidates : candidateCodes fuel w = List.range (2^w.length) := by
    unfold candidateCodes
    rw [powerOfTwo_value,boundedRange_eq fuel room]
  have tests (p : QuarticBinaryField.Word w.length) :
      noFactors w (candidateCodes fuel w) (pack p) = QuarticBinaryField.noProperFactors w.length p := by
    rw [candidates,noFactors_correct _ _ positive]
  have ordered : candidateCodes fuel w = (QuarticBinaryField.allWords w.length).map pack :=
    candidates.trans (allWords_codes _).symm
  have found :
      (candidateCodes fuel w).find? (noFactors w (candidateCodes fuel w)) =
        (QuarticBinaryField.findIrreducibleWord? w.length).map pack := by
    calc
      _ = ((QuarticBinaryField.allWords w.length).map pack).find? (noFactors w (candidateCodes fuel w)) :=
        congrArg (List.find? (noFactors w (candidateCodes fuel w))) ordered
      _ = _ := by
        rw [List.find?_map]
        simp only [Function.comp_def,tests,QuarticBinaryField.findIrreducibleWord?]
  obtain ⟨p,chosen,_⟩ := QuarticBinaryField.findIrreducibleWord?_exists w.length positive
  rw [chosen,Option.map_some] at found
  let i := (candidateCodes fuel w).findIdx (noFactors w (candidateCodes fuel w))
  have at_i : (candidateCodes fuel w)[i]? = some (pack p) := by
    rw [← List.find?_eq_getElem?_findIdx]
    exact found
  have below : i < (candidateCodes fuel w).length := List.getElem?_eq_some_iff.mp at_i |>.choose
  have small : i < 2^w.length := by simpa [candidates] using below
  rw [candidates,List.getElem?_range small] at at_i
  have index : i = pack p := Option.some.inj at_i
  change (if i < (candidateCodes fuel w).length then i else 0) = _
  rw [if_pos below,index,QuarticBinaryField.irreducibleWord,chosen]
  rfl

end RSGPaper.QuarticNumericField

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticNumericReduction

open RSGRecognition
open QuarticNumericField
open EIGNumericRuntime
open EIGRawCoefficients
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

theorem toggle_ofFn {n : ℕ} (w : QuarticBinaryField.Word n) (i : ℕ) (bit : Bool) :
    toggle (List.ofFn w) i bit = List.ofFn (fun k : Fin n => if k.val=i then w k ^^ bit else w k) := by
  unfold toggle indices
  rw [List.length_ofFn,index_map]
  congr 1
  funext k
  simp [read,k.isLt]

theorem toggle_correct {n : ℕ} (w : QuarticBinaryField.Word n) (i : Fin n) (bit : Bool) :
    toggle (List.ofFn w) i.val bit = List.ofFn (QuarticBinaryField.xorAt w i bit) := by
  rw [toggle_ofFn]
  congr 1
  funext k
  simp [QuarticBinaryField.xorAt,Fin.val_inj]

theorem toggle_outside {n : ℕ} (w : QuarticBinaryField.Word n) (i : ℕ) (bit : Bool) (outside : n ≤ i) :
    toggle (List.ofFn w) i bit = List.ofFn w := by
  rw [toggle_ofFn]
  congr 1
  funext k
  have different : k.val ≠ i := by have := k.isLt; omega
  exact if_neg different

private theorem shift_fold (w : Width) (lower degree : ℕ)
    (rows : List (Fin w.length)) (data : QuarticBinaryField.Word (2*w.length)) :
    toggleAll (List.ofFn data)
        (rows.map fun i => (degree-w.length+i.val,lower.testBit i.val)) =
      List.ofFn (rows.foldl (fun acc i =>
        if within : degree-w.length+i.val < 2*w.length then
          QuarticBinaryField.xorAt acc ⟨degree-w.length+i.val,within⟩ (lower.testBit i.val)
        else acc) data) := by
  induction rows generalizing data with
  | nil => rfl
  | cons i rows ih =>
    simp only [List.map_cons,toggleAll,List.foldl_cons]
    by_cases within : degree-w.length+i.val < 2*w.length
    · rw [dif_pos within]
      have changeBit := toggle_correct data ⟨degree-w.length+i.val,within⟩ (lower.testBit i.val)
      change toggleAll (toggle (List.ofFn data) (degree-w.length+i.val) (lower.testBit i.val))
        (rows.map _) = _
      rw [changeBit]
      exact ih _
    · rw [dif_neg within]
      change toggleAll (toggle (List.ofFn data) (degree-w.length+i.val) (lower.testBit i.val))
        (rows.map _) = _
      rw [toggle_outside _ _ _ (Nat.le_of_not_gt within)]
      exact ih _

private theorem shift_correct (w : Width) (lower i : ℕ) (data : QuarticBinaryField.Word (2*w.length)) :
    toggleAll (List.ofFn data) (shiftSteps w lower i) =
      List.ofFn (QuarticBinaryField.shiftXor (unpack w.length lower) i data) := by
  unfold shiftSteps indices QuarticBinaryField.shiftXor
  rw [← finRange_vals,List.map_map]
  exact shift_fold w lower i _ data

theorem pass_correct (w : Width) (lower degree : ℕ) (data : QuarticBinaryField.Word (2*w.length)) :
    pass (List.ofFn data) (w,lower,degree) =
      List.ofFn (QuarticBinaryField.reduceAt (unpack w.length lower) degree data) := by
  unfold pass QuarticBinaryField.reduceAt
  dsimp only
  rw [List.length_ofFn]
  by_cases bounds : w.length ≤ degree ∧ degree < 2*w.length
  · rw [dif_pos bounds]
    have readBit : read (List.ofFn data) degree = data ⟨degree,bounds.2⟩ := by simp [read,bounds.2]
    rw [readBit]
    simp only [bounds.1,bounds.2,decide_true,Bool.true_and]
    split
    · rw [toggle_correct data ⟨degree,bounds.2⟩]
      exact shift_correct w lower degree _
    · rfl
  · rw [dif_neg bounds]
    rcases not_and_or.mp bounds with tooLow | tooHigh
    · simp [tooLow]
    · simp [tooHigh]

theorem reduce_correct (w : Width) (lower : ℕ) (data : QuarticBinaryField.Word (2*w.length)) :
    reduce w lower (List.ofFn data) = List.ofFn (QuarticBinaryField.reduceProduct (unpack w.length lower) data) := by
  unfold reduce reductionSteps indices QuarticBinaryField.reduceProduct
  rw [List.foldl_map]
  generalize (List.range w.length) = offsets
  induction offsets generalizing data with
  | nil => rfl
  | cons i offsets ih =>
    simp only [List.foldl_cons]
    rw [pass_correct]
    exact ih _

theorem multiplyMod_correct (w : Width) (lower a b : ℕ) :
    multiplyMod w lower a b = pack (QuarticBinaryField.multiplyMod (unpack w.length lower)
      (unpack w.length a) (unpack w.length b)) := by
  unfold multiplyMod
  have recorded (f : QuarticBinaryField.Word (2*w.length)) :
      bits (doubleWidth w) (pack f) = List.ofFn f := by
    rw [bits_correct]
    apply List.ext_getElem
    · simp [doubleWidth,two_mul]
    · intro i h₁ h₂
      simp only [List.getElem_ofFn,unpack]
      exact EIGNumericBits.number_testBit _ f ⟨i,by simpa only [List.length_ofFn] using h₂⟩
  have cut (f : QuarticBinaryField.Word (2*w.length)) :
      (List.ofFn f).take w.length = List.ofFn (QuarticBinaryField.truncateWord f) := by
    apply List.ext_getElem
    · simp only [List.length_take,List.length_ofFn,Nat.min_eq_left (by omega : w.length ≤ 2*w.length)]
    · intro i h₁ h₂
      simp only [List.getElem_take,List.getElem_ofFn,QuarticBinaryField.truncateWord]
  simp only [product_correct,recorded,reduce_correct,cut,pack_list]
  rfl

end RSGPaper.QuarticNumericReduction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticNumericFieldOps

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open EIGRawCoefficients
open QuarticNumericField
open QuarticNumericReduction
open OAI.MetricKMedian.Binary.Automatic

theorem unitCode (w : Width) (i : Fin w.length) : power w i.val = pack (QuarticBinaryField.unitWord i) := by
  rw [power_eq w i.isLt.le]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_two_pow]
  by_cases bound : j < w.length
  · have read := number_testBit w.length (QuarticBinaryField.unitWord i) ⟨j,bound⟩
    change (pack (QuarticBinaryField.unitWord i)).testBit j = _ at read
    rw [read]
    simp [QuarticBinaryField.unitWord,eq_comm,Fin.ext_iff]
  · have size : pack (QuarticBinaryField.unitWord i) < 2^j :=
      (EIGBinaryAddress.number_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt bound))
    rw [Nat.testBit_lt_two_pow size]
    have distinct : i.val ≠ j := by have := i.isLt; omega
    simp [distinct]

theorem field_product (w : Width) (a b : QuarticBinaryField.Word w.length) :
    multiplyMod w (pack (QuarticBinaryField.irreducibleWord w.length)) (pack a) (pack b) =
      pack (QuarticBinaryField.wordProduct a b) := by
  rw [multiplyMod_correct,read_pack,read_pack,read_pack]
  rfl

theorem trace_correct (w : Width) (a : QuarticBinaryField.Word w.length) :
    trace w (pack (QuarticBinaryField.irreducibleWord w.length)) (pack a) =
      EIGSiteChecks.toBool (QuarticBinaryField.traceWord a) := by
  unfold trace indices xorSum QuarticBinaryField.traceWord
  rw [xorFold_bits,EIGSiteChecks.fromBool_false,zero_add,index_map,List.map_ofFn,List.sum_ofFn]
  apply congrArg EIGSiteChecks.toBool
  apply Finset.sum_congr rfl
  intro i _
  have bit := number_testBit w.length
    (QuarticBinaryField.multiplyMod (QuarticBinaryField.irreducibleWord w.length) a (QuarticBinaryField.unitWord i)) i
  change (pack _).testBit i.val = _ at bit
  simp only [Function.comp_def]
  rw [unitCode,field_product]
  unfold QuarticBinaryField.wordProduct
  rw [bit]
  rfl

end RSGPaper.QuarticNumericFieldOps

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

theorem data_axes (x : Config) (room : Room x) :
    QuarticNumericLocalRows.dataIndices x = (List.finRange (dataWidth x.2.1)).map Fin.val := by
  rw [finRange_vals]
  unfold QuarticNumericLocalRows.dataIndices widthTokens coreWidth
  rw [List.length_take,Nat.min_eq_left (data_fit x room)]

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

end RSGPaper.QuarticNumericBasicGuardCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace RSGPaper.QuarticNumericModelCorrect

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericModel
open QuarticNumericDataCorrect
open QuarticNumericField
open QuarticNumericCoordinates
open QuarticSliceLayout
open QuarticChannelLayout
open QuarticFiniteIndex
open QuarticComplementPairs
open QuarticBinaryField
open EIGRawCoefficients (xorSum xorFold_bits)

theorem contains_exact (xs : List ℕ) (i : ℕ) : QuarticNumericModel.contains xs i = true ↔ i ∈ xs := by
  simp [QuarticNumericModel.contains,ColorRemovalNumeric.absent,List.all_eq_true]

theorem equal_support_exact (xs ys : List ℕ) : equalSupport xs ys = true ↔ xs.toFinset = ys.toFinset := by
  simp only [equalSupport,subset,Bool.and_eq_true,List.all_eq_true,contains_exact]
  constructor
  · rintro ⟨left,right⟩
    ext i
    simp only [List.mem_toFinset]
    exact ⟨left i,right i⟩
  · intro same
    constructor <;> intro i h
    · rw [← List.mem_toFinset,same] at h
      exact List.mem_toFinset.mp h
    · rw [← List.mem_toFinset,← same] at h
      exact List.mem_toFinset.mp h

private theorem opposite_index (p : Pair) : (pairIndex (opposite p)).val = 5-(pairIndex p).val := by
  revert p
  decide

def termCode {side : ℕ} (t : SliceTerm side) : FieldTerm :=
  ((pairIndex t.allocation).val,t.squared.toNat,t.aux.val,t.left.val,t.right.val)

def namedCode (side : ℕ) (xs : Finset (DataIndex side)) : Finset ℕ :=
  xs.image (fun i => (dataIndex side i).val)

theorem term_support {side : ℕ} (t : SliceTerm side) :
    (support side (termCode t)).toFinset = namedCode side (sliceSupport t) := by
  have left : QuarticNumericData.firstGroup (5-(pairIndex t.allocation).val) =
      (opposite t.allocation).val.1.val := by
    rw [← opposite_index,first_read]
  have right : QuarticNumericData.secondGroup (5-(pairIndex t.allocation).val) =
      (opposite t.allocation).val.2.val := by
    rw [← opposite_index,second_read]
  unfold QuarticNumericModel.support termCode
  simp [left,right,namedCode,sliceSupport,leftCore,rightCore,Finset.image_insert,index_selector,index_aux,index_core]

theorem tags_support (side : ℕ) :
    (tags side).toFinset = namedCode side (polarityTags side) := by
  have expected : (Finset.univ.filter (fun g : Group => g.val<3)) = {0,1,2} := by decide
  unfold tags namedCode polarityTags
  rw [expected]
  simp [tagCoord,index_core,Finset.image_insert]

private theorem trace_code (fuel w : RSGRecognition.Word) (positive : 0 < w.length)
    (room : 2^w.length ≤ fuel.length) (a l r : Fin w.length) (square : Bool) (p : ℕ) :
    QuarticNumericModel.coefficient w (modulus fuel w) (p,square.toNat,a.val,l.val,r.val) =
      EIGSiteChecks.toBool (traceCoefficient square a l r) := by
  unfold QuarticNumericModel.coefficient traceCoefficient
  rw [modulus_correct fuel w positive room,QuarticNumericFieldOps.unitCode w a,
    QuarticNumericFieldOps.unitCode w l,QuarticNumericFieldOps.unitCode w r]
  cases square <;> simp [Bool.toNat,QuarticNumericFieldOps.field_product,QuarticNumericFieldOps.trace_correct,wordProduct]

private theorem trace_cast {n m : ℕ} (h : n=m) (a b c : Fin n) (s : Bool) :
    traceCoefficient s (a.cast h) (b.cast h) (c.cast h) = traceCoefficient s a b c := by
  subst m
  rfl

theorem term_coefficient (fuel : RSGRecognition.Word) {side : ℕ} (room : 2^(side+1) ≤ fuel.length)
    (t : SliceTerm side) :
    QuarticNumericModel.coefficient (coreTokens (fuel,side)) (modulus fuel (coreTokens (fuel,side))) (termCode t) =
      EIGSiteChecks.toBool (QuarticEffectiveModel.coefficient t) := by
  have fit : side+1 ≤ fuel.length := Nat.lt_two_pow_self.le.trans room
  let w := coreTokens (fuel,side)
  have width : w.length=side+1 := by
    unfold w coreTokens
    rw [List.length_take,Nat.min_eq_left fit]
  let a : Fin w.length := t.aux.cast width.symm
  let l : Fin w.length := t.left.cast width.symm
  let r : Fin w.length := t.right.cast width.symm
  have h := trace_code fuel w (by rw [width]; exact Nat.succ_pos _) (by rwa [width]) a l r t.squared
    (pairIndex t.allocation).val
  have same : traceCoefficient t.squared a l r = QuarticEffectiveModel.coefficient t := by
    unfold QuarticEffectiveModel.coefficient
    exact trace_cast width.symm t.aux t.left t.right t.squared
  exact h.trans (congrArg EIGSiteChecks.toBool same)

private def termEquiv (s : ℕ) :
    Pair × Bool × Fin (s+1) × Fin (s+1) × Fin (s+1) ≃ SliceTerm s where
  toFun x := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩
  invFun t := (t.allocation,t.squared,t.aux,t.left,t.right)
  left_inv := by rintro ⟨p,b,a,l,r⟩; rfl
  right_inv := by rintro ⟨p,b,a,l,r⟩; rfl

private def allocated : List Pair := (List.finRange 6).map pairIndex.symm

private def bools : List Bool := [false,true]

private def axes (s : ℕ) : List (Fin (s+1)) := List.finRange (s+1)

private def productTerms (s : ℕ) :=
  allocated.product (bools.product ((axes s).product ((axes s).product (axes s))))

def termList (s : ℕ) : List (SliceTerm s) := (productTerms s).map (termEquiv s)

theorem mem_termList (s : ℕ) (t : SliceTerm s) : t ∈ termList s := by
  apply List.mem_map.mpr
  refine ⟨(termEquiv s).symm t,?_,(termEquiv s).apply_symm_apply t⟩
  unfold productTerms
  change (_,_ ,_,_,_) ∈ allocated ×ˢ (bools ×ˢ (axes s ×ˢ (axes s ×ˢ axes s)))
  simp only [List.mem_product]
  refine ⟨?_,?_,List.mem_finRange _,List.mem_finRange _,List.mem_finRange _⟩
  · exact List.mem_map.mpr ⟨pairIndex t.allocation,List.mem_finRange _,pairIndex.symm_apply_apply _⟩
  · cases t.squared <;> simp [bools,termEquiv]

theorem nodup_terms (s : ℕ) : (termList s).Nodup := by
  unfold termList productTerms
  apply List.Nodup.map (termEquiv s).injective
  have left : allocated.Nodup := List.Nodup.map pairIndex.symm.injective (List.nodup_finRange 6)
  have bs : bools.Nodup := by decide
  have coord : (axes s).Nodup := List.nodup_finRange (s+1)
  exact left.product (bs.product (coord.product (coord.product coord)))

private theorem product_map {A B C D : Type} (l : List A) (r : List B) (f : A → C) (g : B → D) :
    ((l.map f).product (r.map g)) = (l.product r).map (fun q => (f q.1,g q.2)) := by
  unfold List.product
  rw [List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  simp only [List.map_map,Function.comp_def]

theorem terms_exact (fuel : RSGRecognition.Word) (s : ℕ) (fit : s+1 ≤ fuel.length) :
    terms (fuel,s) = (termList s).map termCode := by
  have w : (coreTokens (fuel,s)).length = s+1 := by
    rw [coreTokens,List.length_take,Nat.min_eq_left fit]
  have opts : bools.map Bool.toNat = [0,1] := rfl
  have alloc : allocated.map (fun p => (pairIndex p).val) = List.range 6 := by
    unfold allocated
    rw [List.map_map,← EIGNumericRuntime.finRange_vals]
    apply List.map_congr_left
    intro i _
    simp
  have coords : (axes s).map Fin.val = List.range (s+1) := EIGNumericRuntime.finRange_vals (s+1)
  unfold terms coreTriples indices termList
  rw [w,← opts,← alloc,← coords]
  change ((allocated.map fun p => (pairIndex p).val).product ((bools.map Bool.toNat).product
    (((axes s).map Fin.val).product (((axes s).map Fin.val).product ((axes s).map Fin.val))))) = _
  simp only [product_map,productTerms,List.map_map,Function.comp_def]
  rfl

private theorem sum_terms (s : ℕ) (f : SliceTerm s → Bit) :
    ((termList s).map f).sum = ∑ t : SliceTerm s, f t := by
  classical
  let ts : Finset (SliceTerm s) := ⟨(termList s : Multiset (SliceTerm s)),nodup_terms s⟩
  have full : ts = Finset.univ := by
    ext t
    constructor
    · intro _
      exact Finset.mem_univ _
    · intro _
      change t ∈ (termList s : Multiset (SliceTerm s))
      exact mem_termList s t
  calc
    ((termList s).map f).sum = ∑ t ∈ ts, f t := rfl
    _ = _ := by rw [full]

theorem prepared_exact (fuel : RSGRecognition.Word) (s : ℕ) (room : 2^(s+1) ≤ fuel.length) :
    prepared (fuel,s) =
      (tags s,true)::(termList s).map (fun t => (support s (termCode t),EIGSiteChecks.toBool (QuarticEffectiveModel.coefficient t))) := by
  unfold prepared
  rw [terms_exact fuel s (Nat.lt_two_pow_self.le.trans room)]
  dsimp only [Prod.fst,Prod.snd]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def,term_coefficient fuel room t]

private theorem named_inj (s : ℕ) : Function.Injective (namedCode s) :=
  Finset.image_injective (Fin.val_injective.comp (dataIndex s).injective)

theorem coefficient_at_exact (fuel : RSGRecognition.Word) (s : ℕ) (room : 2^(s+1) ≤ fuel.length)
    (support : Finset (DataIndex s)) (target : List ℕ) (input : target.toFinset = namedCode s support) :
    coefficientAt (prepared (fuel,s)) target =
      EIGSiteChecks.toBool (QuarticEffectiveModel.model s (support.map (QuarticSliceCoefficients.index s).toEmbedding)) := by
  have test (xs : List ℕ) (N : Finset (DataIndex s)) (same : xs.toFinset = namedCode s N) :
      equalSupport xs target = true ↔ N = support := by
    rw [equal_support_exact,same,input]
    exact (named_inj s).eq_iff
  have term (t : SliceTerm s) :
      fromBool (equalSupport (QuarticNumericModel.support s (termCode t)) target &&
        EIGSiteChecks.toBool (QuarticEffectiveModel.coefficient t)) =
        if sliceSupport t=support then QuarticEffectiveModel.coefficient t else 0 := by
    have test := test _ _ (term_support t)
    by_cases h : sliceSupport t=support
    · rw [if_pos h,(test.mpr h)]
      simp
    · have no : equalSupport (QuarticNumericModel.support s (termCode t)) target = false :=
        Bool.eq_false_iff.mpr (fun yes => h (test.mp yes))
      rw [if_neg h,no]
      rfl
  have tag : fromBool (equalSupport (tags s) target && true) = QuarticSliceCoefficients.fixedCubic s support := by
    have test := test _ _ (tags_support s)
    unfold QuarticSliceCoefficients.fixedCubic
    by_cases h : support=polarityTags s
    · rw [if_pos h,(test.mpr h.symm)]
      rfl
    · have no : equalSupport (tags s) target = false :=
        Bool.eq_false_iff.mpr (fun yes => h (test.mp yes).symm)
      rw [if_neg h,no]
      rfl
  have readNamed : (support.map (QuarticSliceCoefficients.index s).toEmbedding).map
      (QuarticSliceCoefficients.index s).symm.toEmbedding = support := by
    rw [Finset.map_map]
    ext x
    simp
  unfold coefficientAt xorSum QuarticEffectiveModel.model
  simp only [prepared_exact fuel s room,List.map_cons,List.foldl_cons,Bool.false_xor,xorFold_bits,
    List.map_map,Function.comp_def,tag,term,sum_terms,readNamed,QuarticEffectiveModel.fixed]

end RSGPaper.QuarticNumericModelCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace RSGPaper.QuarticNumericCoefficientCodes

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open QuarticNumericModel
open QuarticNumericModelCorrect
open QuarticChannelLayout
open QuarticFiniteIndex

theorem by_coordinates (fuel : Word) (s : ℕ) (room : 2^(s+1) ≤ fuel.length)
    (T : Finset (Fin (dataWidth s))) (codes : List ℕ) (exactCodes : codes.toFinset = T.image Fin.val) :
    coefficientAt (prepared (fuel,s)) codes = EIGSiteChecks.toBool (QuarticEffectiveModel.model s T) := by
  let I := QuarticSliceCoefficients.index s
  let named := T.map I.symm.toEmbedding
  have full : named.map I.toEmbedding = T := by
    unfold named
    rw [Finset.map_map]
    ext i
    simp [I]
  have namedCodes : codes.toFinset = namedCode s named := by
    rw [exactCodes]
    unfold namedCode named
    rw [Finset.map_eq_image,Finset.image_image,← QuarticSliceCoefficients.index_is_effective]
    have inv : (fun j : DataIndex s => (I j).val) ∘ I.symm.toEmbedding = Fin.val := by
      funext j
      exact congrArg Fin.val (I.apply_symm_apply j)
    rw [inv]
  have result := coefficient_at_exact fuel s room named codes namedCodes
  rw [show named.map (QuarticSliceCoefficients.index s).toEmbedding = T from full] at result
  exact result

end RSGPaper.QuarticNumericCoefficientCodes

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticNumericLocalFormSums

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticNumericLocalForms

private theorem sum_exists {A : Type} [AddCommMonoid A] [Module Bit A] {n : ℕ}
    (coord : A →ₗ[Bit] Cube n) {a b : ℕ} {f g : A →ₗ[Bit] Bit}
    (left : ∃ p, a=vectorCode (coord p) ∧ ∀ x, CubicGauge.dot (coord x) (coord p)=f x)
    (right : ∃ p, b=vectorCode (coord p) ∧ ∀ x, CubicGauge.dot (coord x) (coord p)=g x) :
    ∃ p, (a ^^^ b)=vectorCode (coord p) ∧ ∀ x, CubicGauge.dot (coord x) (coord p) = (f+g) x := by
  obtain ⟨p,rfl,rp⟩ := left
  obtain ⟨q,rfl,rq⟩ := right
  refine ⟨p+q,?_ ,?_⟩
  · rw [map_add,vectorCode_add]
  · intro x
    rw [map_add,QuarticFirstPolar.dot_right_add,rp,rq,LinearMap.add_apply]

theorem coefficients_add {s a b : ℕ} {f g : Label s →ₗ[Bit] Bit}
    (left : Coefficients s a f) (right : Coefficients s b g) :
    Coefficients s (a ^^^ b) (f+g) :=
  sum_exists ((labelEquiv (dataWidth s) (firstWidth s)).symm.toLinearMap) left right

end RSGPaper.QuarticNumericLocalFormSums

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace RSGPaper.QuarticNumericUpperForms

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open CubicGauge
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericDirectionsCorrect
open QuarticNumericLocalForms
open QuarticNumericBasicGuardCorrect
open QuarticNumericNative
open QuarticNumericLocalRows
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticNumericCouplers
open QuarticGuardTable
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticLiteralDirection (Data Position U)

def upperDirection (s : ℕ) (a : Data s) : Position s := (0,(QuarticProjectedData.lift s a).1,0)

theorem packed_upper (fuel : Word) (s : ℕ) (field : FieldRoom fuel s) (room : Room (config fuel s)) (a : Data s) :
    upperData (config fuel s) (vectorCode a) = nativeCode s (upperDirection s a) := by
  let x := config fuel s
  let v := (QuarticProjectedData.lift s a).1
  have code : vectorCode v = vectorCode a := by
    have read := native_low x room v
    change nativeCode s (QuarticProjectedData.lift s a) = _ at read
    rw [data_lift fuel s field room] at read
    exact read.symm
  have packed := assemble_exact x room (upperDirection s a)
  change assemble x (vectorCode (0 : U s)) (vectorCode v) false = _ at packed
  rw [code,vectorCode_zero] at packed
  change upperData x (vectorCode a) = nativeCode x.2.1 (upperDirection s a)
  refine Eq.trans ?_ packed
  simp [upperData,assemble,splice]

theorem dot_lift (s : ℕ) (a : Data s) (v : U s) :
    CubicGauge.dot (QuarticProjectedData.lift s a).1 v =
      CubicGauge.dot a (QuarticProjectedData.read s (v,0,0)) := by
  let d := dataWidth s
  let t := QuarticEffectiveDirections.padded a
  let L := QuarticNativeSecond.blocks d
  let z := L.symm (t,0,0)
  change CubicGauge.dot z v = _
  have f : L z = (t,0,0) := LinearEquiv.apply_symm_apply _ _
  have pull := QuarticNativeSecond.dot_blocks d z v
  change CubicGauge.dot z v = CubicGauge.dot (L z).1 (L v).1 +
    (CubicGauge.dot (L z).2.1 (L v).2.1+CubicGauge.dot (L z).2.2 (L v).2.2) at pull
  rw [pull,f]
  have zDot {n : ℕ} (w : Cube n) : CubicGauge.dot 0 w=0 := by simp [CubicGauge.dot]
  simp only [Prod.fst,Prod.snd,zDot,add_zero]
  have more := QuarticNativeSecond.dot_split d (d+3) t (L v).1
  have proj : (splitCube d (d+3)) t = (a,0) := LinearEquiv.apply_symm_apply _ _
  rw [more,proj,zDot,add_zero]
  apply congrArg (CubicGauge.dot a)
  funext i
  rw [QuarticProjectedData.read_at]
  change (L v).1 (i.castAdd (d+3)) = v ((layout s).dataInput i)
  have idx : (layout s).dataInput i =
     (i.castAdd (d+3)).castAdd (fieldWidth d+fieldWidth d) := Fin.ext rfl
  rw [idx]
  exact QuarticLiteralDirection.blocks_first_read d v (i.castAdd (d+3))

theorem maps_upper (s : ℕ) (a : Data s) :
    QuarticPrimaryLayout.pairingRow (upperDirection s a) =
      QuarticGuardRows.explicitRow ((CubicGauge.dotLinear a).comp (QuarticProjectedData.read s)) := by
  apply DFunLike.ext
  intro p
  change CubicGauge.dot 0 p.1 + CubicGauge.dot (QuarticProjectedData.lift s a).1 p.2.1 + 0*p.2.2 =
    CubicGauge.dotLinear a (QuarticProjectedData.read s (p.2.1,p.1,0))
  have z : CubicGauge.dot (0 : U s) p.1=0 := by simp [CubicGauge.dot]
  rw [z,zero_add,zero_mul,add_zero,dot_lift,CubicGauge.dotLinear_read]
  rfl

theorem coeff_upper (fuel : Word) (s : ℕ) (field : FieldRoom fuel s) (fit : LabFits (config fuel s)) (a : Data s) :
    Coefficients s (firstMask (config fuel s) (upperData (config fuel s) (vectorCode a)))
      (firstRow (QuarticGuardRows.explicitRow ((CubicGauge.dotLinear a).comp (QuarticProjectedData.read s)))) := by
  let x := config fuel s
  have form : Coefficients s (firstMask x (nativeCode s (upperDirection s a)))
      (firstRow (QuarticPrimaryLayout.pairingRow (upperDirection s a))) :=
    first_form x fit (upperDirection s a)
  have position := packed_upper fuel s field (position_fit x fit) a
  have mask := congrArg (firstMask x) position
  have row := congrArg (fun L : Position s →ₗ[Bit] Bit => firstRow L) (maps_upper s a)
  exact (congrArg₂ (Coefficients s) mask row.symm).mpr form

end RSGPaper.QuarticNumericUpperForms

end

section

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace RSGPaper.QuarticNumericTripleCorrect

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open CubicGauge
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericNativeCorrect
open QuarticNumericDirectionsCorrect
open QuarticNumericModel
open QuarticNumericCoefficientCodes
open QuarticNumericCouplers
open QuarticNumericLocalRows
open QuarticNumericLocalForms
open QuarticNumericUpperForms
open QuarticNumericBasicGuardCorrect
open QuarticNumericEnumerations
open QuarticNumericLayout
open QuarticGuardTable
open QuarticGuardEntries
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticLiteralDirection (Data Position U)
open QuarticGraphSteps (Channel)
open QuarticNumericLocalFormSums (coefficients_add)

private def C (s : ℕ) (i j k : Fin (dataWidth s)) : Data s :=
  fun q => QuarticTripleGuard.tripleCoefficients (QuarticEffectiveModel.model s) i j k {q}

private theorem at_coord (fuel : Word) (s : ℕ) (room : 2^(s+1) ≤ fuel.length)
    (i j k q : Fin (dataWidth s)) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    tripleAt (prepared (fuel,s)) i.val j.val k.val q.val = EIGSiteChecks.toBool (C s i j k q) := by
  have coded : ([q.val,k.val,j.val,i.val] : List ℕ).toFinset =
      (insert k (insert j (insert i ({q} : Finset (Fin (dataWidth s)))))).image Fin.val := by
    simp [Finset.image_insert]
    ext l
    simp
    tauto
  unfold tripleAt C
  rw [QuarticTripleGuard.triple_coeff_read _ ij ik jk,by_coordinates fuel s room _ _ coded]
  by_cases qi : q=i
  · subst q
    simp
  by_cases qj : q=j
  · subst q
    simp [qi]
  by_cases qk : q=k
  · subst q
    simp [qi,qj]
  have iQ : i≠q := Ne.symm qi
  have jQ : j≠q := Ne.symm qj
  have kQ : k≠q := Ne.symm qk
  simp [qi,qj,qk,iQ,jQ,kQ,Fin.val_inj]

theorem mask (x : Config) (room : Room x) (modelRoom : 2^(x.2.1+1) ≤ x.1.length)
    (i j k : Fin (dataWidth x.2.1)) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    tripleMask (x,prepared (x.1,x.2.1)) i.val j.val k.val = vectorCode (C x.2.1 i j k) := by
  unfold tripleMask
  simp only [Prod.fst,Prod.snd]
  rw [data_axes x room,EIGNumericRuntime.finRange_vals,QuarticNumericField.index_map,QuarticNumericField.pack_list]
  unfold QuarticNumericField.pack vectorCode
  exact congrArg (EIGBinaryAddress.number _) (funext (fun q => at_coord x.1 x.2.1 modelRoom i j k q ij ik jk))

private theorem linear_row (s : ℕ) (i j k : Fin (dataWidth s)) :
    CubicGauge.dotLinear (C s i j k) = QuarticTripleRows.linearRow (QuarticEffectiveModel.model s) i j k := by
  apply DFunLike.ext
  intro x
  rw [CubicGauge.dotLinear_read]
  unfold CubicGauge.dot C QuarticTripleRows.linearRow
  simp [Finset.sum_apply,smul_eq_mul]

private theorem assemble_congr (x : Config) {a b c d : ℕ} {e f : Bool}
    (left : a=b) (right : c=d) (bit : e=f) :
    assemble x a c e = assemble x b d f := by
  subst b d f
  rfl

private theorem packed_triple (fuel : Word) (s : ℕ) (fieldRoom : FieldRoom fuel s)
    (r : Room (config fuel s)) (I J K : Fin (dataWidth s)) :
    assemble (config fuel s) (vectorCode (e I+e J+e K)) 0 true =
      nativeCode s (QuarticFixedRows.triple s I J K) := by
  let x := config fuel s
  let d := e I+e J+e K
  let p := QuarticFixedRows.triple s I J K
  have pack := assemble_exact x r p
  have pFirst : vectorCode p.1 = vectorCode d := by
    have raw := data_lift fuel s fieldRoom r d
    let u := (QuarticProjectedData.lift s d).1
    change nativeCode s (u,0,0) = _ at raw
    have low : nativeCode s (u,0,0) = vectorCode u := native_low x r u
    have fst : p.1 = u := by
      change u+0=u
      exact add_zero u
    exact (congrArg (@vectorCode (firstWidth s)) fst).trans (low.symm.trans raw)
  have pSecond : vectorCode p.2.1=0 := by
    have zero : p.2.1 = (0 : QuarticLiteralDirection.U s) := by
      change (0 : QuarticLiteralDirection.U s)+0=0
      exact zero_add 0
    exact (congrArg (@vectorCode (firstWidth s)) zero).trans (vectorCode_zero _)
  have pLast : EIGSiteChecks.toBool p.2.2 = true :=
    congrArg EIGSiteChecks.toBool (QuarticFixedRows.triple_high I J K)
  change assemble x (vectorCode p.1) (vectorCode p.2.1) (EIGSiteChecks.toBool p.2.2) =
    nativeCode s p at pack
  have align : assemble x (vectorCode d) 0 true =
      assemble x (vectorCode p.1) (vectorCode p.2.1) (EIGSiteChecks.toBool p.2.2) :=
    assemble_congr x pFirst.symm pSecond.symm pLast.symm
  exact align.trans pack

attribute [local irreducible] QuarticFixedRows.triple QuarticNumericModel.prepared QuarticEffectiveModel.model

theorem triple_exact_proved (fuel : Word) (s : ℕ) (fieldRoom : FieldRoom fuel s)
    (modelRoom : 2^(s+1) ≤ fuel.length) (fit : LabFits (config fuel s))
    {cs : List (Clause s)} {ch : Channel} {copy : Bool} (i j k : DataIndex s)
    (special : ¬QuarticFreeEntries.IsReal i)
    (ij : dataGroup i≠dataGroup j) (ik : dataGroup i≠dataGroup k) (jk : dataGroup j≠dataGroup k) :
    EncodesEntry (triple (config fuel s,prepared (fuel,s))
      (QuarticSliceCoefficients.index s i).val (QuarticSliceCoefficients.index s j).val
      (QuarticSliceCoefficients.index s k).val)
      (entry (Request.fixedTriple (clauses := cs) (channel := ch) (copy := copy) i j k special ij ik jk)) := by
  let x := config fuel s
  let r := position_fit x fit
  let I := QuarticSliceCoefficients.index s i
  let J := QuarticSliceCoefficients.index s j
  let K := QuarticSliceCoefficients.index s k
  let d := e I+e J+e K
  let p := QuarticFixedRows.triple s I J K
  let a := C s I J K
  let ρ := upperDirection s a
  have ij' : I≠J := fun eq => ij (congrArg dataGroup ((QuarticSliceCoefficients.index s).injective eq))
  have ik' : I≠K := fun eq => ik (congrArg dataGroup ((QuarticSliceCoefficients.index s).injective eq))
  have jk' : J≠K := fun eq => jk (congrArg dataGroup ((QuarticSliceCoefficients.index s).injective eq))
  have data : (unit x I.val ^^^ unit x J.val ^^^ unit x K.val) = vectorCode d := by
    have iCode : unit x I.val = vectorCode (e I) := data_unit x r I
    have jCode : unit x J.val = vectorCode (e J) := data_unit x r J
    have kCode : unit x K.val = vectorCode (e K) := data_unit x r K
    rw [iCode,jCode,kCode]
    unfold d
    rw [vectorCode_add,vectorCode_add]
  have pCode : assemble x (vectorCode d) 0 true = nativeCode s p :=
    packed_triple fuel s fieldRoom r I J K
  have coefficient : tripleMask (x,prepared (fuel,s)) I.val J.val K.val = vectorCode a :=
    mask x r modelRoom I J K ij' ik' jk'
  have ρCode : upperData x (vectorCode a) = nativeCode s ρ := packed_upper fuel s fieldRoom r a
  have read := QuarticEffectiveModel.triple_correct s
  have firstRowForm : Coefficients s (firstMask x (upperData x (vectorCode a)))
      (firstRow (QuarticGuardRows.explicitRow
        ((QuarticTripleRows.linearRow (QuarticEffectiveModel.model s) I J K).comp (QuarticProjectedData.read s)))) := by
    rw [← linear_row s I J K]
    exact coeff_upper fuel s fieldRoom fit a
  refine ⟨?_,?_,?_⟩
  · change assemble x (unit x I.val ^^^ unit x J.val ^^^ unit x K.val) 0 true = _
    rw [data,pCode]
    rfl
  · change Coefficients s ((unit x I.val ^^^ unit x J.val ^^^ unit x K.val) ^^^
      firstMask x (upperData x (tripleMask (x,prepared (fuel,s)) I.val J.val K.val))) (tripleRecord i j k).1
    rw [data,coefficient,← read]
    have mapped := coefficients_add (data_form x fit d) firstRowForm
    have readP := QuarticFixedRows.triple_read I J K
    change QuarticProjectedData.read s p = d at readP
    change Coefficients s (vectorCode d ^^^ firstMask x (upperData x (vectorCode a)))
      (dataRow (CubicGauge.dotLinear (QuarticProjectedData.read s p)) +
        firstRow (QuarticGuardRows.explicitRow
          ((QuarticTripleRows.linearRow (QuarticEffectiveModel.model s) I J K).comp (QuarticProjectedData.read s))))
    rw [readP]
    exact mapped
  · change (coefficientAt (prepared (fuel,s)) [K.val,J.val,I.val] ^^
      pairing x (upperData x (tripleMask (x,prepared (fuel,s)) I.val J.val K.val))
        (firstProfile x (assemble x (unit x I.val ^^^ unit x J.val ^^^ unit x K.val) 0 true))) =
          EIGSiteChecks.toBool (tripleRecord i j k).2
    have profile : firstProfile x (nativeCode s p) =
        nativeCode s (QuarticLiteralDirection.firstProfile s p) := first_profile_exact x r p
    have pair : pairing x (nativeCode s ρ) (nativeCode s (QuarticLiteralDirection.firstProfile s p)) =
        EIGSiteChecks.toBool (QuarticFirstPolar.pairing ρ (QuarticLiteralDirection.firstProfile s p)) :=
      pairing_exact x r ρ (QuarticLiteralDirection.firstProfile s p)
    rw [data,coefficient,pCode,ρCode,profile,pair,
      by_coordinates fuel s modelRoom {K,J,I} _ (by simp [Finset.image_insert]),
      ← EIGLinearSystem.toBool_add,← read]
    apply congrArg EIGSiteChecks.toBool
    unfold QuarticEffectiveModel.triple
    have pRead := congrArg (fun m : Position s →ₗ[Bit] Bit => m (QuarticLiteralDirection.firstProfile s p)) (maps_upper s a)
    change QuarticFirstPolar.pairing ρ (QuarticLiteralDirection.firstProfile s p) = _ at pRead
    rw [show CubicGauge.dotLinear a = QuarticTripleRows.linearRow (QuarticEffectiveModel.model s) I J K
      from linear_row s I J K] at pRead
    exact congrArg (fun q => QuarticEffectiveModel.model s {K,J,I}+q) pRead

end RSGPaper.QuarticNumericTripleCorrect

end

theorem solution :
∀ (fuel : RSGRecognition.Word) (s : ℕ),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    2 ^ (s + 1) ≤ List.length fuel →
      RSGPaper.QuarticNumericLocalForms.LabFits (RSGPaper.QuarticNumericDirections.config fuel s) →
        ∀ {cs : List (RSGPaper.QuarticGuardTable.Clause s)} {ch : RSGPaper.QuarticGraphSteps.Channel} {copy : Bool}
          (i j k : RSGPaper.QuarticChannelLayout.DataIndex s) (special : ¬RSGPaper.QuarticFreeEntries.IsReal i)
          (ij : RSGPaper.QuarticChannelLayout.dataGroup i ≠ RSGPaper.QuarticChannelLayout.dataGroup j)
          (ik : RSGPaper.QuarticChannelLayout.dataGroup i ≠ RSGPaper.QuarticChannelLayout.dataGroup k)
          (jk : RSGPaper.QuarticChannelLayout.dataGroup j ≠ RSGPaper.QuarticChannelLayout.dataGroup k),
          RSGPaper.QuarticNumericLocalForms.EncodesEntry
            (RSGPaper.QuarticNumericCouplers.triple
              (RSGPaper.QuarticNumericDirections.config fuel s, RSGPaper.QuarticNumericModel.prepared (fuel, s))
              ↑((RSGPaper.QuarticSliceCoefficients.index s) i) ↑((RSGPaper.QuarticSliceCoefficients.index s) j)
              ↑((RSGPaper.QuarticSliceCoefficients.index s) k))
            (RSGPaper.QuarticGuardEntries.entry (RSGPaper.QuarticGuardTable.Request.fixedTriple (clauses := cs) (channel := ch) (copy := copy) i j k special ij ik jk)) := by
  exact RSGPaper.QuarticNumericTripleCorrect.triple_exact_proved
#print axioms solution
