-- Prove2me | solution 1 for RSGPaper.QuarticNumericStepScheduleExact.scheduled
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:02:53.431182+00:00
-- url     : https://prove2.me/submissions/254f56c4-21f9-476e-98c3-9355a040fcf4

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_09.hex_a2.Thm_RSGPaper_QuarticNumericClauseStep_clause_step
import Theorems.hex_4b.hex_d9.Thm_RSGPaper_QuarticNumericStepChannels_matched_channel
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

namespace RSGPaper.QuarticGuardEntries

open QuarticGraphSteps
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticEffectiveSteps
open QuarticEffectiveLinearForms
open ChartNumericInput

variable {side : ℕ}

theorem equalNative_correct (x y : Position side) : equalNative x y = true ↔ x = y := by
  unfold equalNative
  rw [decide_eq_true_eq]
  exact ((vectorCode_injective _).comp (layout side).position.symm.injective).eq_iff

end RSGPaper.QuarticGuardEntries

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

end RSGPaper.QuarticNumericLayout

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

theorem start_lt (w : ℕ) (i : Factor) : factorStart w (factorCode i) ≤ 14*w+2 := by
  rcases i with ⟨j,b⟩|b
  · have first : factorCode (.inl (j,b)) < 14 := by
      have h := j.isLt
      cases b <;> simp [factorCode,Bool.toNat] <;> omega
    simp only [factorStart,if_pos first]
    exact (Nat.mul_le_mul_right w first.le).trans (Nat.le_add_right _ _)
  · cases b <;> simp [factorCode,factorStart,Bool.toNat] <;> omega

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

theorem flatten_code_add (w : ℕ) (v z : (i : Factor) → Pos (width (fun _ => w) i)) :
    vectorCode (flatten w (v+z)) = (vectorCode (flatten w v) ^^^ vectorCode (flatten w z)) := by
  rw [flatten_add,vectorCode_add]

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

theorem factor_insert (fuel : Word) (w : ℕ) (fits : 14*w+2 ≤ fuel.length)
    (i : Factor) (u : Pos (width (fun _ => w) i)) :
    splice fuel (factorStart w (factorCode i)) 0 (vectorCode u) =
      vectorCode (flatten w (Pi.single i u)) := by
  let s := factorStart w (factorCode i)
  let n := width (fun _ => w) i
  let single : (j : Factor) → Pos (width (fun _ => w) j) := Pi.single i u
  let v := flatten w single
  have place (j : Fin n) : (addresses w ⟨i,j⟩).val=s+j.val := address_val w i j
  apply Nat.eq_of_testBit_eq
  intro k
  rw [shiftBit fuel ((start_lt w i).trans fits)]
  change (if k < s then false else (vectorCode u).testBit (k-s)) = (vectorCode v).testBit k
  by_cases active : s ≤ k ∧ k-s < n
  · let j : Fin n := ⟨k-s,active.2⟩
    have atK : (addresses w ⟨i,j⟩).val=k := by
      rw [place]
      simp [j,Nat.add_sub_of_le active.1]
    have old := codeBit v (addresses w ⟨i,j⟩)
    rw [atK] at old
    rw [if_neg (Nat.not_lt_of_ge active.1),old,show (vectorCode u).testBit (k-s) = toBool (u j) from codeBit u j]
    have reads := congrArg (fun a => single a.1 a.2) ((addresses w).symm_apply_apply ⟨i,j⟩)
    change v (addresses w ⟨i,j⟩) = single i j at reads
    rw [reads]
    simp [single]
  · have zero : (if k < s then false else (vectorCode u).testBit (k-s)) = false := by
      by_cases h : k < s
      · exact if_pos h
      · rw [if_neg h,codeBit_out u (by omega : n ≤ k-s)]
    rw [zero]
    by_cases extent : k < 14*w+2
    · let j : Fin (14*w+2) := ⟨k,extent⟩
      let a := (addresses w).symm j
      have same : a.1 ≠ i := by
        intro eq
        have numbered : (addresses w a).val=k := congrArg Fin.val ((addresses w).apply_symm_apply j)
        obtain ⟨l,p⟩ := a
        change l=i at eq
        subst l
        rw [place] at numbered
        have pp := p.isLt
        exact active (by omega)
      rw [show (vectorCode v).testBit k = toBool (v j) from codeBit v j]
      change false = toBool (single a.1 a.2)
      unfold single
      rw [Pi.single_eq_of_ne same]
      rfl
    · rw [codeBit_out v (Nat.le_of_not_gt extent)]

theorem dot_factors (w : ℕ) (z c : (i : Factor) → Pos (width (fun _ => w) i)) :
    CubicGauge.dot (flatten w z) (flatten w c) = ∑ i, CubicGauge.dot (z i) (c i) := by
  unfold CubicGauge.dot
  rw [← Equiv.sum_comp (addresses w)]
  have point (a : (i : Factor) × Fin (width (fun _ => w) i)) :
      flatten w z (addresses w a) * flatten w c (addresses w a) = z a.1 a.2 * c a.1 a.2 := by
    have eq := (addresses w).symm_apply_apply a
    change (z ((addresses w).symm (addresses w a)).1 ((addresses w).symm (addresses w a)).2) *
      (c ((addresses w).symm (addresses w a)).1 ((addresses w).symm (addresses w a)).2) = _
    rw [eq]
  rw [Finset.sum_congr rfl (fun i _ => point i),Fintype.sum_sigma]

theorem dot_single_factor (w : ℕ) (z : (i : Factor) → Pos (width (fun _ => w) i))
    (i : Factor) (u : Pos (width (fun _ => w) i)) :
    CubicGauge.dot (flatten w z) (flatten w (Pi.single i u)) = CubicGauge.dot (z i) u := by
  rw [dot_factors,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ ne
    rw [Pi.single_eq_of_ne ne]
    simp [CubicGauge.dot]
  · simp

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

end RSGPaper.QuarticNumericNativeCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000

namespace RSGPaper.QuarticNumericStepPositions

open RSGRecognition
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericNative
open QuarticNumericSteps
open QuarticNumericCoordinates
open QuarticNumericProfile
open QuarticGraphSteps
open QuarticEffectiveChart
open QuarticCanonicalProfiles
open QuarticChannelLayout

theorem at_factor (x : Config) (room : PositionFits x)
    (i : Factor) (a : Pos (width (fun _ => posWidth x.2.1) i)) :
    posAt x (factorCode i) (vectorCode a) =
      vectorCode (flatten (posWidth x.2.1) (Pi.single i a)) := by
  unfold posAt shiftInto
  rw [position_width]
  exact factor_insert _ _ room i a

private theorem one : vectorCode (1 : Pos 1) = 1 := by decide

theorem binary_at (x : Config) (room : PositionFits x) (b : Bool) :
    posAt x (factorCode (.inr b)) 1 =
      vectorCode (flatten (posWidth x.2.1) (binaryGeometry b)) := by
  rw [← one]
  exact at_factor x room (.inr b) 1

end RSGPaper.QuarticNumericStepPositions

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace RSGPaper.QuarticNumericGlobalForms

open RSGRecognition
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericSteps
open QuarticNumericCoordinates
open QuarticNumericProfile
open QuarticNumericKernelCorrect
open QuarticNumericLocalForms
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticGraphSteps
open QuarticEffectiveChart
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticProfileKernel
open QuarticGuardTable

theorem insert_label (x : Config) (fit : LabelSpaceFits x)
    (f : Factor) (a : Lab (width (fun _ => labWidth x.2.1) f)) :
    labAt x (factorCode f) (vectorCode a) =
      vectorCode (flatten (labWidth x.2.1) (Pi.single f a)) := by
  unfold labAt shiftInto
  exact factor_insert _ _ fit f a

theorem global_label_width (x : Config) (fit : LabelSpaceFits x) :
    (QuarticNumericPalette.labelFuel (base x)).length = 14*labWidth x.2.1+2 := by
  unfold QuarticNumericPalette.labelFuel
  rw [List.length_take]
  change min (14*labWidth x.2.1+2) x.1.length = 14*labWidth x.2.1+2
  exact Nat.min_eq_left fit

private theorem marker_code : vectorCode (1 : Pos 1) = 1 := by decide

private theorem marker_dot (z : Pos 1) :
    CubicGauge.dot z 1 = z 0 := by
  simp [CubicGauge.dot,Fin.sum_univ_one]

theorem guard_mask (x : Config) (fit : LabelSpaceFits x) (j : Channel) (copy : Bool)
    {cs : List (Clause x.2.1)} {raw : QuarticNumericLocalRows.Entry}
    (t : QuarticGuardEntries.Entry cs j copy) (correct : EncodesEntry raw t) :
    Mask (base x) (guardMask x (factorCode (primary j copy)) raw)
      ((package t.2.val).1.comp (readLabel (primary j copy)) + (package t.2.val).2 • markerLabel _) := by
  obtain ⟨position,⟨a,mask,reads⟩,bit⟩ := correct
  let A := labelCube x.2.1 a
  let baseCoeff : Labels (fun _ => labWidth x.2.1) := Pi.single (primary j copy) A
  let markerCoeff : Labels (fun _ => labWidth x.2.1) := Pi.single marker 1
  let c := t.2.val.2
  have flag (q : Bit) : (if EIGSiteChecks.toBool q then vectorCode (flatten (labWidth x.2.1) markerCoeff) else 0) =
      vectorCode (flatten (labWidth x.2.1) (q • markerCoeff)) := by
    have values : ∀ q : Bit, q=0 ∨ q=1 := by decide
    rcases values q with rfl|rfl
    · change (0:ℕ) = vectorCode (flatten (labWidth x.2.1) ((0:Bit) • markerCoeff))
      rw [zero_smul]
      exact (vectorCode_zero _).symm
    · rw [one_smul]
      rfl
  have code : guardMask x (factorCode (primary j copy)) raw =
      vectorCode (flatten (labWidth x.2.1) (baseCoeff+c • markerCoeff)) := by
    change (labAt x (factorCode (primary j copy)) raw.2.1 ^^^
      (if raw.2.2 then labAt x (factorCode marker) 1 else 0)) = _
    have markerPacked : labAt x (factorCode marker) 1 =
        vectorCode (flatten (labWidth x.2.1) markerCoeff) := by
      rw [← marker_code]
      exact insert_label x fit marker 1
    rw [mask,bit,markerPacked,insert_label x fit]
    change (_ ^^^ (if EIGSiteChecks.toBool c then vectorCode (flatten (labWidth x.2.1) markerCoeff) else 0)) = _
    rw [flag,← flatten_code_add]
  intro z
  rw [code]
  unfold labelCode
  rw [dot_correct _ (global_label_width x fit)]
  apply congrArg EIGSiteChecks.toBool
  change CubicGauge.dot (flatten (labWidth x.2.1) z)
    (flatten (labWidth x.2.1) (baseCoeff+c • markerCoeff)) =
    t.2.val.1 ((layout x.2.1).label (z (primary j copy))) + c*z marker 0
  rw [flatten_add,QuarticFirstPolar.dot_right_add]
  have scaled : flatten (labWidth x.2.1) (c • markerCoeff) = c • flatten (labWidth x.2.1) markerCoeff := rfl
  rw [scaled,QuarticFirstPolar.dot_right_smul]
  unfold baseCoeff markerCoeff
  rw [dot_single_factor,dot_single_factor,marker_dot]
  have aligned : labelCube x.2.1 ((layout x.2.1).label (z (primary j copy))) = z (primary j copy) :=
    (layout x.2.1).label.symm_apply_apply _
  exact congrArg (fun t => t+c*z marker 0)
    ((congrArg (fun z => CubicGauge.dot z A) aligned).symm.trans
      (reads ((layout x.2.1).label (z (primary j copy)))))

end RSGPaper.QuarticNumericGlobalForms

end

section

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200

namespace RSGPaper.QuarticNumericClauseStep

open RSGRecognition
open ChartNumericInput
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericNativeCorrect
open QuarticNumericClauseInput
open QuarticNumericSAT
open QuarticNumericSATCorrect
open QuarticNumericSteps
open QuarticNumericStepPositions
open QuarticNumericProfile
open QuarticNumericGlobalForms
open QuarticNumericKernelCorrect
open QuarticNumericCoordinates
open QuarticGraphSteps
open QuarticGraphColors
open QuarticCanonicalProfiles
open QuarticChannelLayout
open QuarticGuardTable

variable {fuel : Word} {s : ℕ}

theorem binary_steps (x : Config) (room : PositionFits x)
    (R : Rules (fun _ => posWidth x.2.1) (fun _ => labWidth x.2.1)) :
    List.Forall₂ (StepMask (QuarticNumericGlobalForms.base x) R)
      [.binary false,.binary true] (binarySteps x) :=
  .cons ⟨QuarticNumericStepPositions.binary_at x room false,.nil⟩
    (.cons ⟨QuarticNumericStepPositions.binary_at x room true,.nil⟩ .nil)

end RSGPaper.QuarticNumericClauseStep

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

end RSGPaper.QuarticNumericEnumerations

end

section

set_option autoImplicit false
set_option maxHeartbeats 1950000

namespace RSGPaper.QuarticNumericGuardMaskLists

open RSGRecognition
open ChartNumericInput
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericProfile
open QuarticNumericLocalForms
open QuarticNumericGlobalForms
open QuarticNumericKernelCorrect
open QuarticGraphSteps
open QuarticCanonicalProfiles
open QuarticChannelLayout
open QuarticGraphColors
open QuarticGuardTable
open QuarticGuardEntries
open QuarticProfileKernel

variable {x : Config}
variable {cs : List (Clause x.2.1)} {j : Channel} {copy : Bool}

private def linear (x : Config) (j : Channel) (copy : Bool)
    (row : (Lab (labWidth x.2.1) →ₗ[Bit] Bit) × Bit) :
    Labels (fun _ => labWidth x.2.1) →ₗ[Bit] Bit :=
  row.1.comp (readLabel (primary j copy))+row.2 • markerLabel _

private theorem filter_pair {A B C D : Type} {P : A → B → Prop} {Q : C → D → Prop}
    {as : List A} {bs : List B} (related : List.Forall₂ P as bs)
    (test : A → Bool) (checked : B → Bool) (f : A → C) (g : B → D)
    (keep : ∀ a b, P a b → test a = checked b)
    (each : ∀ a b, P a b → Q (f a) (g b)) :
    List.Forall₂ Q ((as.filter test).map f) ((bs.filter checked).map g) := by
  induction related with
  | nil => exact .nil
  | @cons a b as bs h _ ih =>
    cases selected : checked b with
    | false =>
      have no := (keep a b h).trans selected
      simpa only [List.filter_cons,no,selected,Bool.false_eq_true,if_false] using ih
    | true =>
      have yes := (keep a b h).trans selected
      simpa only [List.filter_cons,yes,selected,if_true,List.map_cons] using (List.Forall₂.cons (each a b h) ih)

theorem masks (a : Pos (posWidth x.2.1)) (fit : LabelSpaceFits x)
    {as : List QuarticNumericLocalRows.Entry} {bs : List (Entry cs j copy)}
    (entries : List.Forall₂ EncodesEntry as bs) :
    List.Forall₂ (Mask (QuarticNumericGlobalForms.base x))
      (QuarticNumericSteps.guardRows x (factorCode (primary j copy)) (vectorCode a) as)
      ((rowsAt bs ((layout x.2.1).position a)).map (linear x j copy)) := by
  let p := (layout x.2.1).position a
  have pCode : nativeCode x.2.1 p = vectorCode a := by
    unfold nativeCode
    exact congrArg vectorCode ((layout x.2.1).position.symm_apply_apply a)
  let rawTest (t : QuarticNumericLocalRows.Entry) : Bool := decide (t.1=vectorCode a)
  let typedTest (t : Entry cs j copy) := equalNative p t.1
  let rawWord := QuarticNumericSteps.guardMask x (factorCode (primary j copy))
  let typedRow (t : Entry cs j copy) := linear x j copy (package t.2.val)
  have keep (raw : QuarticNumericLocalRows.Entry) (typed : Entry cs j copy) (h : EncodesEntry raw typed) :
      rawTest raw = typedTest typed := by
    apply Bool.eq_iff_iff.mpr
    change decide (raw.1=vectorCode a)=true ↔ equalNative p typed.1=true
    rw [decide_eq_true_eq,equalNative_correct]
    calc
      _ ↔ nativeCode x.2.1 typed.1 = nativeCode x.2.1 p :=
        Iff.of_eq (congrArg₂ (·=·) h.1 pCode.symm)
      _ ↔ p=typed.1 :=
        ((vectorCode_injective _).comp (layout x.2.1).position.symm.injective).eq_iff.trans eq_comm
  have emit (raw : QuarticNumericLocalRows.Entry) (typed : Entry cs j copy) (h : EncodesEntry raw typed) :
      Mask (QuarticNumericGlobalForms.base x) (rawWord raw) (typedRow typed) :=
    guard_mask x fit j copy typed h
  unfold QuarticNumericSteps.guardRows rowsAt
  rw [List.map_map]
  exact filter_pair entries rawTest typedTest rawWord typedRow keep emit

end RSGPaper.QuarticNumericGuardMaskLists

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200

namespace RSGPaper.QuarticNumericStepChannels

open RSGRecognition
open ChartNumericInput
open EIGNumericRuntime
open QuarticCompilerSizes
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericSteps
open QuarticNumericLocalRows
open QuarticNumericEnumerations
open QuarticNumericGlobalForms
open QuarticNumericStepPositions
open QuarticNumericLocalForms
open QuarticNumericKernelCorrect
open QuarticNumericGuards
open QuarticGraphSteps
open QuarticGraphColors
open QuarticProfileKernel
open QuarticGuardTable
open QuarticEffectiveSteps
open QuarticCanonicalProfiles
open QuarticNumericSAT (RawGuardClause)

theorem pair_flatMap_same {A B C : Type} (xs : List A) (rel : B → C → Prop)
    (f : A → List B) (g : A → List C) (each : ∀ a, List.Forall₂ rel (f a) (g a)) :
    List.Forall₂ rel (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons a tail ih => exact pair_append (each a) ih

end RSGPaper.QuarticNumericStepChannels

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4100

namespace RSGPaper.QuarticNumericStepAssembly

open RSGRecognition
open ChartNumericInput
open EIGNumericRuntime
open QuarticNumericDirections
open QuarticNumericSteps
open QuarticNumericStepChannels
open QuarticNumericEnumerations
open QuarticGraphSteps
open QuarticGraphColors
open QuarticGuardTable
open QuarticEffectiveSteps
open QuarticCanonicalProfiles
open QuarticNumericSAT (RawGuardClause)

private theorem listed_clauses {s : ℕ} (dirs : ClauseDirections s) (cs : List (Clause s)) :
    (cs.map fun c => Step.clause (dirs c)).filter (validBit dirs cs) = cs.map (fun c => Step.clause (dirs c)) := by
  apply List.filter_eq_self.mpr
  intro item inside
  obtain ⟨c,present,rfl⟩ := List.mem_map.mp inside
  change cs.any (fun q => equalClause (posWidth s) (dirs c) (dirs q)) = true
  exact List.any_eq_true.mpr ⟨c,present,(equalClause_correct _ _ _).mpr rfl⟩

theorem typed_schedule (x : Config) (dirs : ClauseDirections x.2.1) (cs : List (Clause x.2.1)) :
    validSteps dirs cs = ((List.finRange 7).flatMap (channelCandidates x dirs cs) ++
      [.binary false,.binary true]) ++ cs.map (fun c => .clause (dirs c)) := by
  have markers : ([.binary false,.binary true] : List (StepAt x.2.1)).filter (validBit dirs cs) =
    [.binary false,.binary true] := rfl
  unfold validSteps QuarticEffectiveSteps.candidates channelCandidates QuarticNumericAtPoint.candidates
  simp only [List.filter_append,List.filter_flatMap,markers,listed_clauses]

theorem matched_steps (x : Config) (m : QuarticNumericModel.Model) (data : List RawGuardClause)
    (dirs : ClauseDirections x.2.1) (cs : List (Clause x.2.1))
    (rel : StepAt x.2.1 → QuarticNumericPalette.Step → Prop)
    (each : ∀ j : Channel, List.Forall₂ rel (channelCandidates x dirs cs j) (channelSteps ((x,m),data) j.val))
    (markers : List.Forall₂ rel [.binary false,.binary true] (binarySteps x))
    (clauses : List.Forall₂ rel (cs.map (fun c => .clause (dirs c))) (data.map (clauseStep x))) :
    List.Forall₂ rel (validSteps dirs cs) (steps ((x,m),data)) := by
  let plan : Plan := ((x,m),data)
  have all :
      List.Forall₂ rel ((List.finRange 7).flatMap (channelCandidates x dirs cs))
        ((List.range 7).flatMap (channelSteps plan)) := by
    rw [← finRange_vals,List.flatMap_map]
    exact pair_flatMap_same (List.finRange 7) rel (channelCandidates x dirs cs)
      (fun j => channelSteps plan j.val) each
  rw [typed_schedule x dirs cs]
  exact pair_append (pair_append all markers) clauses

end RSGPaper.QuarticNumericStepAssembly

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticNumericStepRuleReads

open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGraphSteps
open QuarticGraphColors
open QuarticGuardReindex

variable {s : ℕ}

theorem high (ops : QuarticEffectiveGuards.Operations s) (cs : List (Clause s)) :
    (QuarticCompiledPalette.rules ops cs).high = fun _ => QuarticPrimaryLayout.high (layout s) := rfl

theorem comparison (ops : QuarticEffectiveGuards.Operations s) (cs : List (Clause s)) :
    (QuarticCompiledPalette.rules ops cs).comparisonRows =
      fun _ => QuarticPrimaryLayout.comparisonRows (layout s) := rfl

private theorem read_guard_projection {d r : Channel → ℕ} (R S : Rules d r) (g : GuardRows d r)
    (agrees : R = replaceGuards S g) : R.guardRows = g := by
  subst R
  rfl

theorem guards (ops : QuarticEffectiveGuards.Operations s) (cs : List (Clause s))
    (j : Channel) (copy : Bool) (p : Pos (posWidth s)) :
    (QuarticCompiledPalette.rules ops cs).guardRows j copy p =
      QuarticEffectiveGuards.guardRows ops cs j copy p := by
  have row : (QuarticCompiledPalette.rules ops cs).guardRows = QuarticEffectiveGuards.guardRows ops cs :=
    read_guard_projection (QuarticCompiledPalette.rules ops cs) (QuarticGuardTable.rules cs)
      (QuarticEffectiveGuards.guardRows ops cs) (QuarticCompiledPalette.rules_correct ops cs)
  exact congrFun (congrFun (congrFun row j) copy) p

end RSGPaper.QuarticNumericStepRuleReads

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4300

namespace RSGPaper.QuarticNumericStepScheduleExact

open RSGRecognition
open ChartNumericInput
open QuarticCompilerSizes
open EIGNumericRuntime
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericNativeCorrect
open QuarticNumericLocalForms
open QuarticNumericSteps
open QuarticNumericLocalRows
open QuarticNumericGuards
open QuarticNumericEnumerations
open QuarticNumericGlobalForms
open QuarticNumericStepPositions
open QuarticNumericKernelCorrect
open QuarticNumericClauseStep
open QuarticNumericClauseInput
open QuarticNumericSAT
open QuarticNumericSATCorrect
open QuarticGraphSteps
open QuarticGraphColors
open QuarticProfileKernel
open QuarticGuardTable
open QuarticEffectiveSteps
open QuarticEffectiveGuards
open QuarticCanonicalProfiles
open QuarticNumericStepChannels
open QuarticNumericStepAssembly

attribute [local irreducible] QuarticNumericModel.prepared QuarticEffectiveGraph.operations

theorem scheduled_proved (fuel : Word) (s : ℕ) (data : List RawGuardClause) (field : FieldRoom fuel s)
    (nativeSize : 2^posWidth s ≤ fuel.length) (posFit : PositionFits (config fuel s))
    (labelFit : LabelSpaceFits (config fuel s)) (localFit : LabFits (config fuel s))
    (positive : 0 < s) (wellFormed : ∀ c ∈ data, ValidClause s c)
    (rowAgree : GuardAgreement fuel s data) :
    let x := config fuel s
    let cs := data.map (QuarticNumericSATCorrect.decode s)
    let o := QuarticEffectiveGraph.operations s
    List.Forall₂ (StepMask (QuarticNumericGlobalForms.base x) (QuarticCompiledPalette.rules o cs))
      (validSteps (QuarticCompiledPalette.directions o) cs)
      (steps ((x,QuarticNumericModel.prepared (fuel,s)),data)) := by
  let x := config fuel s
  let cs := data.map (QuarticNumericSATCorrect.decode s)
  let o := QuarticEffectiveGraph.operations s
  let R := QuarticCompiledPalette.rules o cs
  let dirs := QuarticCompiledPalette.directions o
  let rel := StepMask (QuarticNumericGlobalForms.base x) R
  let plan : Plan := ((x,QuarticNumericModel.prepared (fuel,s)),data)
  have standard : dirs = clauseDirections := QuarticCompiledPalette.directions_correct o
  have high : R.high = fun _ => QuarticPrimaryLayout.high (QuarticChannelLayout.layout s) :=
    QuarticNumericStepRuleReads.high o cs
  have compare : R.comparisonRows = fun _ => QuarticPrimaryLayout.comparisonRows (QuarticChannelLayout.layout s) :=
    QuarticNumericStepRuleReads.comparison o cs
  have rowMap (j : Channel) (copy : Bool) (p : Pos (posWidth s)) :
      R.guardRows j copy p = QuarticEffectiveGuards.guardRows o cs j copy p :=
    QuarticNumericStepRuleReads.guards o cs j copy p
  have localRead (j : Channel) (p : Pos (posWidth s)) (copy : Bool) :
      List.Forall₂ (Mask (QuarticNumericGlobalForms.base x))
        (QuarticNumericSteps.guardRows x (QuarticNumericProfile.factorCode (primary j copy)) (vectorCode p)
          (allEntries ((x,QuarticNumericModel.prepared (fuel,s)),j.val,data) copy))
        (rowMaps R (.guard j copy p)) := by
    let raw := QuarticNumericSteps.guardRows x (QuarticNumericProfile.factorCode (primary j copy))
      (vectorCode p) (allEntries ((x,QuarticNumericModel.prepared (fuel,s)),j.val,data) copy)
    let asMap (r : (Lab (labWidth s) →ₗ[QuarticGraphSteps.Bit] QuarticGraphSteps.Bit) × QuarticGraphSteps.Bit) :
        Labels (fun _ => labWidth s) →ₗ[QuarticGraphSteps.Bit] QuarticGraphSteps.Bit :=
      r.1.comp (readLabel (primary j copy))+r.2 • markerLabel _
    have packed : rowMaps R (.guard j copy p) = (R.guardRows j copy p).map asMap := rfl
    have linked := packed.trans (congrArg (List.map asMap) (rowMap j copy p))
    have masks : List.Forall₂ (Mask (QuarticNumericGlobalForms.base x)) raw
        ((QuarticEffectiveGuards.guardRows o cs j copy p).map asMap) :=
      QuarticNumericGuardMaskLists.masks (x := x) (cs := cs) (j := j) (copy := copy) p labelFit (rowAgree j copy)
    exact (congrArg (List.Forall₂ (Mask (QuarticNumericGlobalForms.base x)) raw) linked).mpr masks
  have channel (j : Channel) :
      List.Forall₂ rel (channelCandidates x dirs cs j) (channelSteps plan j.val) :=
    matched_channel x (QuarticNumericModel.prepared (fuel,s)) data R posFit labelFit localFit
      nativeSize high compare dirs cs j (localRead j)
  have binary : List.Forall₂ rel ([.binary false,.binary true] : List (StepAt s)) (binarySteps x) :=
    binary_steps x posFit R
  let read := QuarticNumericSATCorrect.decode s
  let f (c : RawGuardClause) : StepAt s := .clause (dirs (read c))
  have valid (c : RawGuardClause) (inside : c ∈ data) : rel (f c) (clauseStep x c) := by
    have stepEq : f c = .clause (clauseDirections (read c)) :=
      congrArg Step.clause (congrFun standard (read c))
    exact (congrArg (fun q => rel q (clauseStep x c)) stepEq).mpr
      (clause_step fuel s field posFit positive c (wellFormed c inside) R)
  have clauses : List.Forall₂ rel (cs.map (fun c => .clause (dirs c))) (data.map (clauseStep x)) := by
    unfold cs
    rw [List.map_map]
    exact pair_map data f (clauseStep x) rel valid
  exact matched_steps x (QuarticNumericModel.prepared (fuel,s)) data dirs cs rel channel binary clauses

end RSGPaper.QuarticNumericStepScheduleExact

end

theorem solution :
∀ (fuel : RSGRecognition.Word) (s : ℕ) (data : List RSGPaper.QuarticNumericSAT.RawGuardClause),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    2 ^ RSGPaper.QuarticCanonicalProfiles.posWidth s ≤ List.length fuel →
      RSGPaper.QuarticNumericStepPositions.PositionFits (RSGPaper.QuarticNumericDirections.config fuel s) →
        RSGPaper.QuarticNumericGlobalForms.LabelSpaceFits (RSGPaper.QuarticNumericDirections.config fuel s) →
          RSGPaper.QuarticNumericLocalForms.LabFits (RSGPaper.QuarticNumericDirections.config fuel s) →
            0 < s →
              (∀ c ∈ data, RSGPaper.QuarticNumericClauseInput.ValidClause s c) →
                RSGPaper.QuarticNumericStepScheduleExact.GuardAgreement fuel s data →
                  let x := RSGPaper.QuarticNumericDirections.config fuel s;
                  have cs := List.map (RSGPaper.QuarticNumericSATCorrect.decode s) data;
                  have o := RSGPaper.QuarticEffectiveGraph.operations s;
                  List.Forall₂
                    (RSGPaper.QuarticNumericKernelCorrect.StepMask (RSGPaper.QuarticNumericGlobalForms.base x)
                      (RSGPaper.QuarticCompiledPalette.rules o cs))
                    (RSGPaper.QuarticEffectiveSteps.validSteps (RSGPaper.QuarticCompiledPalette.directions o) cs)
                    (RSGPaper.QuarticNumericSteps.steps ((x, RSGPaper.QuarticNumericModel.prepared (fuel, s)), data)) := by
  exact RSGPaper.QuarticNumericStepScheduleExact.scheduled_proved
#print axioms solution
