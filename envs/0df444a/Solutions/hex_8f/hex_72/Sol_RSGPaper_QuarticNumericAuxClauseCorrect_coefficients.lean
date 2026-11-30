-- Prove2me | solution 1 for RSGPaper.QuarticNumericAuxClauseCorrect.coefficients
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:27:26.955753+00:00
-- url     : https://prove2.me/submissions/090e0d88-d1ed-4b5a-9774-46018e8697e4

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_02.hex_94.Thm_RSGPaper_QuarticNumericAuxCorrect_auxiliary_mask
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
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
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
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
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

namespace RSGPaper.EIGLinearSystem

open EIGAmbientLabel
open EIGLinearSolve
open EIGSiteChecks
open scoped BigOperators

theorem basis_sum {n : ℕ} (a : Bits n) : (∑ i : Fin n, a i • basis i) = a := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [basis]
  · intro i _ different
    simp [basis, Pi.single_eq_of_ne different.symm]
  · simp

theorem apply_basis {n : ℕ} (f : Bits n →ₗ[Bit] Bit) (a : Bits n) :
    f a = ∑ i : Fin n, f (basis i) * a i := by
  conv_lhs => rw [← basis_sum a]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]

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
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticCoreProjection

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticSliceRead
open QuarticCoreCoordinates
open QuarticSliceCoefficients

variable {side : ℕ}

theorem corePart_read (x : Data side) (i : DataIndex side) :
    corePart side x (index side i) = if hasCore i then x (index side i) else 0 := by
  rw [corePart,QuarticMask.project_read,(index side).symm_apply_apply]

end RSGPaper.QuarticCoreProjection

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

private theorem core_small {side : ℕ} (g : Group) (i : Fin (side+1)) : core side g.val i.val < 4*(side+1) := by
  have lower : g.val+1 ≤ 4 := g.isLt
  have upper := Nat.mul_le_mul_right (side+1) lower
  rw [Nat.add_mul,one_mul] at upper
  unfold core
  omega

open RSGRecognition
open ChartNumericInput
open EIGSiteChecks
open BooleanMonomials

theorem core_address (s : ℕ) (d : DataIndex s) :
    QuarticCoreProjection.hasCore d = true ↔ (dataIndex s d).val < 4*(s+1) := by
  rcases d with ⟨g,i⟩|p|⟨p,b,i⟩
  · rw [index_core]
    exact ⟨fun _ => core_small g i,fun _ => rfl⟩
  · change false = true ↔ (dataIndex s (QuarticChannelLayout.selector p)).val < _
    rw [index_selector]
    simp [QuarticNumericData.selector]
  · change false = true ↔ (dataIndex s (auxiliary p b i)).val < _
    rw [index_aux]
    simp [aux] <;> omega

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

theorem shiftBit (fuel : Word) {start : ℕ} (fit : start ≤ fuel.length) (x k : ℕ) :
    (splice fuel start 0 x).testBit k = (if k < start then false else x.testBit (k-start)) := by
  rw [splice,cap_eq _ fit,Nat.testBit_two_pow_mul_add _ (by positivity : 0 < (2:ℕ)^start)]
  simp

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

theorem native_low (x : Config) (room : Room x) (u : QuarticLiteralDirection.U x.2.1) :
    nativeCode x.2.1 (u,0,0) = vectorCode u := by
  have packing := assemble_exact x room ((u,0,0) : QuarticLiteralDirection.Position x.2.1)
  change assemble x (vectorCode u) (vectorCode (0 : QuarticLiteralDirection.U x.2.1)) false = _ at packing
  rw [← packing,vectorCode_zero,assemble]
  simp [splice]

end RSGPaper.QuarticNumericNativeCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticNumericAuxCorrect

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open CubicGauge
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericCoordinates
open QuarticNumericCouplers
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticNumericDataCorrect
open QuarticLiteralDirection (Data)
open QuarticCoreProjection

theorem aux_at (s : ℕ) (p : Data s) (i : Fin (dataWidth s)) :
    QuarticCoreProjection.auxPart s p i = if i.val < 4*(s+1) then 0 else p i := by
  let d := (QuarticFiniteIndex.dataIndex s).symm i
  have idx : QuarticSliceCoefficients.index s d = i := by
    rw [QuarticSliceCoefficients.index_is_effective]
    exact (QuarticFiniteIndex.dataIndex s).apply_symm_apply i
  have core := corePart_read p d
  rw [idx] at core
  have test := core_address s d
  have addr : (QuarticFiniteIndex.dataIndex s d).val=i.val := by
    rw [← QuarticSliceCoefficients.index_is_effective,idx]
  rw [addr] at test
  change p i + corePart s p i = _
  rw [core]
  by_cases h : i.val < 4*(s+1)
  · rw [if_pos h,if_pos (test.mpr h),QuarticCayley.double]
  · have f : hasCore d = false := Bool.eq_false_iff.mpr (fun p => h (test.mp p))
    rw [if_neg h,f]
    exact add_zero _

theorem aux_part_exact (x : Config) (room : Room x) (p : Data x.2.1) :
    QuarticNumericCouplers.auxPart x (vectorCode p) = vectorCode (QuarticCoreProjection.auxPart x.2.1 p) := by
  let n := 4*(x.2.1+1)
  have enough : n ≤ x.1.length := by
    have fit := data_fit x room
    unfold n dataWidth at *
    omega
  unfold QuarticNumericCouplers.auxPart
  rw [cap_eq _ enough]
  have div := Nat.mod_add_div (vectorCode p) (2^n)
  have cleared : vectorCode p-vectorCode p%2^n = splice x.1 n 0 (vectorCode p / 2^n) := by
    rw [splice,cap_eq _ enough,add_zero]
    omega
  change vectorCode p-vectorCode p%2^n = _
  rw [cleared]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [shiftBit x.1 enough]
  by_cases fit : k < dataWidth x.2.1
  · let i : Fin (dataWidth x.2.1) := ⟨k,fit⟩
    have read := codeBit (QuarticCoreProjection.auxPart x.2.1 p) i
    rw [aux_at] at read
    change (if k<n then false else (vectorCode p / 2^n).testBit (k-n)) = _ 
    change (vectorCode (QuarticCoreProjection.auxPart x.2.1 p)).testBit k =
      EIGSiteChecks.toBool (if k<n then 0 else p i) at read
    rw [read]
    by_cases low : k < n
    · rw [if_pos low,if_pos low]
      rfl
    · rw [if_neg low,if_neg low,Nat.testBit_div_two_pow,Nat.sub_add_cancel (Nat.le_of_not_gt low)]
      exact codeBit p i
  · rw [codeBit_out _ (Nat.le_of_not_gt fit)]
    by_cases low : k < n
    · rw [if_pos low]
    · rw [if_neg low,Nat.testBit_div_two_pow,Nat.sub_add_cancel (Nat.le_of_not_gt low)]
      exact codeBit_out p (Nat.le_of_not_gt fit)

end RSGPaper.QuarticNumericAuxCorrect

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
open QuarticNumericLocalRows
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticGuardTable
open QuarticGuardEntries
open QuarticCanonicalProfiles
open QuarticChannelLayout
open QuarticGraphSteps (Channel)
open QuarticLiteralDirection (Data Position)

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
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticNumericAuxCorrect

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open CubicGauge
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericCoordinates
open QuarticNumericCouplers
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticNumericDataCorrect
open QuarticLiteralDirection (Data)
open QuarticCoreProjection
open QuarticNumericNative (unit)

theorem data_form_reads (s : ℕ) (f : Data s →ₗ[Bit] Bit) (v : Data s) :
    CubicGauge.dot (rowCoefficients s f) v = f v := by
  have eBasis (i : Fin (dataWidth s)) : e i=EIGLinearSystem.basis i := by
    funext j
    by_cases h : j=i
    · simp [EIGLinearSystem.basis,e,indicator,h]
    · simp [EIGLinearSystem.basis,e,indicator,h,Pi.single_eq_of_ne h]
  unfold CubicGauge.dot rowCoefficients
  rw [EIGLinearSystem.apply_basis f v]
  apply Finset.sum_congr rfl
  intro i _
  rw [eBasis]

end RSGPaper.QuarticNumericAuxCorrect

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

namespace RSGPaper.QuarticNumericAuxClauseCorrect

open RSGRecognition
open BooleanMonomials
open CubicGauge
open ChartNumericInput
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericNativeCorrect
open QuarticNumericAuxCorrect
open QuarticNumericUpperForms
open QuarticNumericLocalForms
open QuarticNumericBasicGuardCorrect
open QuarticNumericCouplers
open QuarticChannelLayout
open QuarticGuardTable
open QuarticGuardEntries
open QuarticGraphSteps (Channel)
open QuarticLiteralDirection (Data)

theorem aux_symmetric (s : ℕ) (u v : Data s) :
    CubicGauge.dot (QuarticCoreProjection.auxPart s u) v =
      CubicGauge.dot u (QuarticCoreProjection.auxPart s v) := by
  unfold CubicGauge.dot
  apply Finset.sum_congr rfl
  intro i _
  rw [aux_at,aux_at]
  split <;> simp [*]

theorem coefficients_proved (fuel : Word) (s : ℕ) (field : FieldRoom fuel s) (modelRoom : 2^(s+1) ≤ fuel.length)
    (fit : LabFits (config fuel s)) (u l : Data s) (ann : QuarticAuxJoint.Ann u (CubicGauge.dotLinear l)) :
    let cfg := config fuel s
    Coefficients s (auxiliaryClause (cfg,QuarticNumericModel.prepared (fuel,s)) (vectorCode u) (vectorCode l)).2.1
      (dataRow ((CubicGauge.dotLinear l).comp (QuarticCoreProjection.auxPart s))+
        firstRow (QuarticAuxJoint.row u (CubicGauge.dotLinear l) ann)) := by
  let cfg := config fuel s
  let input := (cfg,QuarticNumericModel.prepared (fuel,s))
  let Q := QuarticAuxSlope.slope (QuarticAuxJoint.model s) u (CubicGauge.dotLinear l) ann
  let a := rowCoefficients s Q
  have native := position_fit cfg fit
  have aux_code : QuarticNumericCouplers.auxPart cfg (vectorCode l) =
      vectorCode (QuarticCoreProjection.auxPart s l) := aux_part_exact cfg native l
  have slope_code : auxiliaryMask input (vectorCode u) (vectorCode l) = vectorCode a :=
    auxiliary_mask cfg native modelRoom u l ann
  change Coefficients s (QuarticNumericCouplers.auxPart cfg (vectorCode l) ^^^
    QuarticNumericLocalRows.firstMask cfg (upperData cfg (auxiliaryMask input (vectorCode u) (vectorCode l)))) _
  rw [aux_code,slope_code]
  apply QuarticNumericLocalFormSums.coefficients_add
  · have eq : CubicGauge.dotLinear (QuarticCoreProjection.auxPart s l) =
        (CubicGauge.dotLinear l).comp (QuarticCoreProjection.auxPart s) := by
      apply DFunLike.ext
      intro v
      simp only [CubicGauge.dotLinear_read,LinearMap.comp_apply]
      exact aux_symmetric s l v
    rw [← eq]
    exact data_form cfg fit (QuarticCoreProjection.auxPart s l)
  · have qr : CubicGauge.dotLinear a=Q := by
      apply DFunLike.ext
      intro v
      rw [CubicGauge.dotLinear_read]
      exact data_form_reads s Q v
    have row : QuarticAuxJoint.row u (CubicGauge.dotLinear l) ann =
        QuarticGuardRows.explicitRow (Q.comp (QuarticProjectedData.read s)) := rfl
    have adjust := (congrArg (fun f : Data s →ₗ[Bit] Bit =>
      firstRow (QuarticGuardRows.explicitRow (f.comp (QuarticProjectedData.read s)))) qr).trans
        (congrArg (fun f : QuarticLiteralDirection.Position s →ₗ[Bit] Bit => firstRow f) row.symm)
    have typed := coeff_upper fuel s field fit a
    exact (congrArg (Coefficients s
      (QuarticNumericLocalRows.firstMask cfg (upperData cfg (vectorCode a)))) adjust).mp typed

end RSGPaper.QuarticNumericAuxClauseCorrect

end

theorem solution :
∀ (fuel : RSGRecognition.Word) (s : ℕ),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    2 ^ (s + 1) ≤ List.length fuel →
      RSGPaper.QuarticNumericLocalForms.LabFits (RSGPaper.QuarticNumericDirections.config fuel s) →
        ∀ (u l : RSGPaper.QuarticLiteralDirection.Data s)
          (ann : RSGPaper.QuarticAuxJoint.Ann u (RSGPaper.CubicGauge.dotLinear l)),
          have cfg := RSGPaper.QuarticNumericDirections.config fuel s;
          RSGPaper.QuarticNumericLocalForms.Coefficients s
            (RSGPaper.QuarticNumericCouplers.auxiliaryClause (cfg, RSGPaper.QuarticNumericModel.prepared (fuel, s))
                  (RSGPaper.ChartNumericInput.vectorCode u) (RSGPaper.ChartNumericInput.vectorCode l)).2.1
            (RSGPaper.QuarticGuardTable.dataRow
                (RSGPaper.CubicGauge.dotLinear l ∘ₗ RSGPaper.QuarticCoreProjection.auxPart s) +
              RSGPaper.QuarticGuardTable.firstRow
                (RSGPaper.QuarticAuxJoint.row u (RSGPaper.CubicGauge.dotLinear l) ann)) := by
  exact RSGPaper.QuarticNumericAuxClauseCorrect.coefficients_proved
#print axioms solution
