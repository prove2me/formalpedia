-- Prove2me | solution 1 for RSGPaper.QuarticNumericStepChannels.matched_channel
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:02:52.631189+00:00
-- url     : https://prove2.me/submissions/22db8d95-80ef-4c80-ad7e-b23e49d7e84b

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

theorem geometry_bit (x : Config) (room : Room x) (a : Pos (posWidth x.2.1)) :
    (high x (vectorCode a) && dotNative x (lower x (vectorCode a)) (upper x (vectorCode a))) =
      QuarticEffectiveSteps.geometryBit x.2.1 a := by
  let p := (positionEquiv (firstWidth x.2.1)) a
  have exactCode : nativeCode x.2.1 p = vectorCode a := by
    unfold nativeCode p
    rw [LinearEquiv.symm_apply_apply]
  rw [← exactCode]
  unfold QuarticEffectiveSteps.geometryBit
  rw [high_exact,lower_exact x room,upper_exact x room,dot_native x room]
  rfl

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

theorem native_room (x : Config) (room : PositionFits x) : Room x := by
  unfold PositionFits Room at *
  omega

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

theorem comparison_position (x : Config) (room : PositionFits x) (j : Channel) (a : Pos (posWidth x.2.1)) :
    comparisonPos x j.val (vectorCode a) =
      vectorCode (flatten (posWidth x.2.1) (comparison j a)) := by
  change (posAt x (factorCode (primary j false)) (vectorCode a) ^^^
      posAt x (factorCode (primary j true)) (vectorCode a) ^^^ posAt x (factorCode (.inr false)) 1) = _
  rw [at_factor x room (primary j false),at_factor x room (primary j true),
    binary_at x room false,← flatten_code_add,← flatten_code_add]
  rfl

private theorem append_parity (n : ℕ) (matter : Positions (fun _ => n)) (q : Bit) :
    (vectorCode (flatten n matter) ^^^
      (if EIGSiteChecks.toBool q then vectorCode (flatten n (binaryGeometry true)) else 0)) =
      vectorCode (flatten n (matter+q • binaryGeometry true)) := by
  have values : ∀ c : Bit, c=0 ∨ c=1 := by decide
  rcases values q with rfl|rfl
  · simp only [zero_smul,add_zero,EIGSiteChecks.toBool,zero_ne_one,decide_false,Bool.false_eq_true,if_false,Nat.xor_zero]
  · simp only [one_smul,EIGSiteChecks.toBool,decide_true,if_true]
    exact (flatten_code_add _ _ _).symm

theorem guard_position (x : Config) (room : PositionFits x) (j : Channel) (copy : Bool)
    (a : Pos (posWidth x.2.1)) :
    guardPosition x (factorCode (primary j copy)) (vectorCode a) =
      vectorCode (flatten (posWidth x.2.1) (guard (fun _ => QuarticPrimaryLayout.high (layout x.2.1)) j copy a)) := by
  let n := posWidth x.2.1
  let p := (layout x.2.1).position a
  let b := p.2.2
  let a₁ : Positions (fun _ => n) := primaryGeometry j copy a
  let a₂ : Positions (fun _ => n) := binaryGeometry false
  let a₃ : Positions (fun _ => n) := binaryGeometry true
  have read : nativeCode x.2.1 p = vectorCode a := by
    unfold nativeCode
    exact congrArg vectorCode ((layout x.2.1).position.symm_apply_apply a)
  have flag : high x (vectorCode a) = EIGSiteChecks.toBool b := by
    exact (congrArg (high x) read).symm.trans (high_exact x p)
  have first : posAt x (factorCode (primary j copy)) (vectorCode a) =
      vectorCode (flatten n a₁) := at_factor x room _ _
  have marker : posAt x (factorCode (.inr false)) 1 = vectorCode (flatten n a₂) :=
    binary_at x room false
  have parity : posAt x (factorCode (.inr true)) 1 = vectorCode (flatten n a₃) :=
    binary_at x room true
  have raw : guardPosition x (factorCode (primary j copy)) (vectorCode a) =
      (vectorCode (flatten n (a₁+a₂)) ^^^
        (if EIGSiteChecks.toBool b then vectorCode (flatten n a₃) else 0)) := by
    change (posAt x (factorCode (primary j copy)) (vectorCode a) ^^^
      posAt x (factorCode (.inr false)) 1 ^^^
      (if high x (vectorCode a) then posAt x (factorCode (.inr true)) 1 else 0)) = _
    rw [first,marker,parity,flag,← flatten_code_add]
  exact raw.trans (append_parity n (a₁+a₂) b)

end RSGPaper.QuarticNumericStepPositions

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

theorem second_mask_exact (x : Config) (fit : LabFits x) (p : Position x.2.1) :
    secondMask x (nativeCode x.2.1 p) = vectorCode (labelCube x.2.1 (0,0,p)) := by
  have dataRoom := data_fit x (position_fit x fit)
  have posRoom := position_fit x fit
  have combined : dataWidth x.2.1+posWidth x.2.1 ≤ x.1.length := by
    change dataWidth x.2.1+(posWidth x.2.1+posWidth x.2.1) ≤ x.1.length at fit
    omega
  have zero : nativeCode x.2.1 (0 : Position x.2.1) = 0 := by simp [nativeCode,vectorCode_zero]
  rw [label_splice x fit,vectorCode_zero,zero,secondMask,position_width]
  unfold QuarticNumericData.coreWidth splice
  simp only [cap_eq _ dataRoom,cap_eq _ posRoom,cap_eq _ combined,add_zero,pow_add,mul_assoc]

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

theorem second_form (x : Config) (fit : LabFits x) (p : Position x.2.1) :
    Coefficients x.2.1 (secondMask x (nativeCode x.2.1 p)) (secondRow (QuarticPrimaryLayout.pairingRow p)) := by
  refine ⟨(0,0,p),second_mask_exact x fit p,?_⟩
  intro y
  rw [label_dot]
  change CubicGauge.dot y.1 0 + (QuarticFirstPolar.pairing y.2.1 0+QuarticFirstPolar.pairing y.2.2 p) =
    QuarticFirstPolar.pairing p y.2.2
  simp [CubicGauge.dot,QuarticFirstPolar.pairing,QuarticFirstPolar.dot_swap,mul_comm]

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

end RSGPaper.QuarticNumericGlobalForms

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticNumericComparisonMask

open ChartNumericInput
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericSteps
open QuarticNumericCoordinates
open QuarticNumericProfile
open QuarticNumericKernelCorrect
open QuarticNumericLocalForms
open QuarticNumericGlobalForms
open QuarticGraphSteps
open QuarticEffectiveChart
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticProfileKernel
open QuarticGuardTable

private def doubleAxis (d : ℕ) (j : Channel) (a : Lab d) : Labels (fun _ => d) :=
  Pi.single (primary j false) a + Pi.single (primary j true) a

private theorem packed (x : Config) (fit : LabelSpaceFits x) (j : Channel) (a : Lab (labWidth x.2.1)) :
    comparisonMask x j.val (vectorCode a) =
      vectorCode (flatten (labWidth x.2.1) (doubleAxis (labWidth x.2.1) j a)) := by
  let d := labWidth x.2.1
  let p : Labels (fun _ => d) := Pi.single (primary j false) a
  let q : Labels (fun _ => d) := Pi.single (primary j true) a
  have left : labAt x (factorCode (primary j false)) (vectorCode a) = vectorCode (flatten d p) :=
    insert_label x fit (primary j false) a
  have right : labAt x (factorCode (primary j true)) (vectorCode a) = vectorCode (flatten d q) :=
    insert_label x fit (primary j true) a
  change (labAt x (factorCode (primary j false)) (vectorCode a) ^^^
    labAt x (factorCode (primary j true)) (vectorCode a)) = vectorCode (flatten d (p+q))
  exact (congrArg₂ Nat.xor left right).trans (flatten_code_add d p q).symm

private theorem read_both (d : ℕ) (j : Channel) (a : Lab d)
    (L : Lab d →ₗ[Bit] Bit) (reads : ∀ v, CubicGauge.dot v a = L v)
    (z : Labels (fun _ => d)) :
    CubicGauge.dot (flatten d z) (flatten d (doubleAxis d j a)) =
      (L.comp (readLabel (primary j false)+readLabel (primary j true))) z := by
  unfold doubleAxis
  rw [flatten_add,QuarticFirstPolar.dot_right_add,dot_single_factor,dot_single_factor,reads,reads]
  change L (z (primary j false))+L (z (primary j true)) = L (z (primary j false)+z (primary j true))
  exact (map_add L _ _).symm

private theorem comparison_of_coefficients (x : Config) (fit : LabelSpaceFits x) (j : Channel)
    (a : Lab (labWidth x.2.1)) (L : Lab (labWidth x.2.1) →ₗ[Bit] Bit)
    (reads : ∀ v, CubicGauge.dot v a = L v) :
    Mask (base x) (comparisonMask x j.val (vectorCode a))
      (L.comp (readLabel (primary j false)+readLabel (primary j true))) := by
  intro z
  rw [packed x fit j a]
  exact (dot_correct _ (global_label_width x fit) _ _).trans
    (congrArg EIGSiteChecks.toBool (read_both (labWidth x.2.1) j a L reads z))

theorem comparison_mask (x : Config) (fit : LabelSpaceFits x) (j : Channel) {m : ℕ}
    (ℓ : Label x.2.1 →ₗ[Bit] Bit) (codes : Coefficients x.2.1 m ℓ) :
    Mask (base x) (comparisonMask x j.val m)
      ((ℓ.comp (layout x.2.1).label.toLinearMap).comp (readLabel (primary j false)+readLabel (primary j true))) := by
  obtain ⟨c,eq,read⟩ := codes
  let a := labelCube x.2.1 c
  let L : Lab (labWidth x.2.1) →ₗ[Bit] Bit := ℓ.comp (layout x.2.1).label.toLinearMap
  have readings (v : Lab (labWidth x.2.1)) : CubicGauge.dot v a = L v := by
    have circle : labelCube x.2.1 ((layout x.2.1).label v) = v := (layout x.2.1).label.symm_apply_apply v
    have reading : CubicGauge.dot (labelCube x.2.1 ((layout x.2.1).label v)) a = L v :=
      read ((layout x.2.1).label v)
    exact (congrArg (fun t => CubicGauge.dot t a) circle).symm.trans reading
  intro z
  have packing := congrArg (fun w => QuarticNumericPalette.dot (QuarticNumericPalette.labelFuel (base x))
    (labelCode (base x) z) (comparisonMask x j.val w)) eq
  have run := comparison_of_coefficients x fit j a L readings z
  exact packing.trans run

end RSGPaper.QuarticNumericComparisonMask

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

theorem data_axes (x : Config) (room : Room x) :
    QuarticNumericLocalRows.dataIndices x = (List.finRange (dataWidth x.2.1)).map Fin.val := by
  rw [finRange_vals]
  unfold QuarticNumericLocalRows.dataIndices widthTokens coreWidth
  rw [List.length_take,Nat.min_eq_left (data_fit x room)]

theorem pair_append {A B : Type} {p : A → B → Prop} {as bs : List A} {cs ds : List B}
    (front : List.Forall₂ p as cs) (back : List.Forall₂ p bs ds) : List.Forall₂ p (as++bs) (cs++ds) := by
  induction front with
  | nil => exact back
  | cons h _ ih => exact .cons h ih

end RSGPaper.QuarticNumericEnumerations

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

variable {x : Config}
variable {cs : List (Clause x.2.1)} {j : Channel} {copy : Bool}

end RSGPaper.QuarticNumericBasicGuardCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1950000

namespace RSGPaper.QuarticNumericComparisonCorrect

open RSGRecognition
open ChartNumericInput
open CubicGauge
open BooleanMonomials
open QuarticNumericDirections
open QuarticNumericSteps
open QuarticNumericNative
open QuarticNumericNativeCorrect
open QuarticNumericLocalForms
open QuarticNumericGlobalForms
open QuarticNumericEnumerations
open QuarticNumericBasicGuardCorrect
open QuarticNumericComparisonMask
open QuarticCanonicalProfiles
open QuarticChannelLayout
open QuarticGraphSteps
open QuarticGraphColors
open QuarticProfileKernel
open QuarticNumericKernelCorrect

private theorem native_unit (x : Config) (room : Room x) (i : Fin (dataWidth x.2.1)) :
    nativeCode x.2.1 (QuarticFirstCorrection.uAxis ((layout x.2.1).dataInput i)) = unit x i.val := by
  change nativeCode x.2.1 (e ((layout x.2.1).dataInput i),0,0) = _
  rw [native_low x room]
  have ei : ((layout x.2.1).dataInput i).val = i.val := rfl
  have code := unit_exact x (native_fit x room) ((layout x.2.1).dataInput i)
  rw [ei] at code
  rw [code]
  apply congrArg vectorCode
  funext k
  by_cases h : k=(layout x.2.1).dataInput i
  · simp [e,indicator,EIGLinearSystem.basis,h]
  · simp [e,indicator,EIGLinearSystem.basis,h,Pi.single_eq_of_ne h]

private theorem data_row (x : Config) (fit : LabFits x) (i : Fin (dataWidth x.2.1)) :
    Coefficients x.2.1 (unit x i.val) (QuarticGuardTable.dataRow (LinearMap.proj i)) := by
  have packed := data_unit x (position_fit x fit) i
  rw [packed]
  have p : CubicGauge.dotLinear (e i) = LinearMap.proj i := by
    apply DFunLike.ext
    intro v
    exact (CubicGauge.dotLinear_read _ _).trans (QuarticDataTensor.dot_basis v i)
  rw [← p]
  exact data_form x fit (e i)

private def comparisonRow (x : Config) (j : Channel) (l : Lab (labWidth x.2.1) →ₗ[BooleanMonomials.Bit] BooleanMonomials.Bit) :
    Labels (fun _ => labWidth x.2.1) →ₗ[BooleanMonomials.Bit] BooleanMonomials.Bit :=
  l.comp (readLabel (primary j false)+readLabel (primary j true))

private theorem matching_filter {I J A B C : Type} {P : I → Prop} [DecidablePred P]
    (xs : List I) (code : I → J) (test : J → Bool) (raw : J → A)
    (value : I → B) (format : B → C) (relation : A → C → Prop)
    (kept : ∀ i, test (code i)=true ↔ P i)
    (match_row : ∀ i, relation (raw (code i)) (format (value i))) :
    List.Forall₂ relation (((xs.map code).filter test).map raw)
      ((xs.filterMap (fun i => if P i then some (value i) else none)).map format) := by
  induction xs with
  | nil => exact .nil
  | cons i rest ih =>
    by_cases accepted : P i
    · have yes := (kept i).mpr accepted
      simpa only [List.map_cons,List.filter_cons,List.filterMap_cons,yes,if_true,if_pos accepted] using
        (List.Forall₂.cons (match_row i) ih)
    · have no := Bool.eq_false_iff.mpr (fun h => accepted ((kept i).mp h))
      simpa only [List.map_cons,List.filter_cons,List.filterMap_cons,no,Bool.false_eq_true,if_false,if_neg accepted]
        using ih

private theorem comparison_data (x : Config) (fit : LabFits x) (space : LabelSpaceFits x)
    (j : Channel) (a : Pos (posWidth x.2.1)) (axes : List (Fin (dataWidth x.2.1))) :
    List.Forall₂ (Mask (QuarticNumericGlobalForms.base x))
      (((axes.map Fin.val).filter (fun i => decide (vectorCode a=unit x i))).map
        (fun i => comparisonMask x j.val (unit x i)))
      ((axes.filterMap (fun i => if (layout x.2.1).position a=QuarticFirstCorrection.uAxis ((layout x.2.1).dataInput i)
        then some (QuarticPrimaryLayout.dataRow (layout x.2.1) i) else none)).map (comparisonRow x j)) := by
  let position := (layout x.2.1).position
  let P (i : Fin (dataWidth x.2.1)) : Prop :=
    position a = QuarticFirstCorrection.uAxis ((layout x.2.1).dataInput i)
  let emitted (i : ℕ) := comparisonMask x j.val (unit x i)
  let expected := QuarticPrimaryLayout.dataRow (layout x.2.1)
  let pred (i : ℕ) := decide (vectorCode a=unit x i)
  have eq : vectorCode a = nativeCode x.2.1 (position a) := by
    unfold nativeCode
    exact congrArg vectorCode ((layout x.2.1).position.symm_apply_apply a).symm
  have agrees (i : Fin (dataWidth x.2.1)) : pred i.val=true ↔ P i := by
    have right := native_unit x (position_fit x fit) i
    change decide (vectorCode a=unit x i.val)=true ↔ position a=QuarticFirstCorrection.uAxis ((layout x.2.1).dataInput i)
    rw [decide_eq_true_eq]
    have form := congrArg₂ (· = ·) eq right.symm
    exact (Iff.of_eq form).trans (((vectorCode_injective _).comp position.symm.injective).eq_iff)
  have sound (i : Fin (dataWidth x.2.1)) :
      Mask (QuarticNumericGlobalForms.base x) (emitted i.val) (comparisonRow x j (expected i)) :=
    comparison_mask x space j (QuarticGuardTable.dataRow (LinearMap.proj i)) (data_row x fit i)
  exact matching_filter axes Fin.val pred emitted expected (comparisonRow x j) _ agrees sound

theorem rows (x : Config) (fit : LabFits x) (space : LabelSpaceFits x)
    (R : Rules (fun _ => posWidth x.2.1) (fun _ => labWidth x.2.1))
    (std : R.comparisonRows = fun _ => QuarticPrimaryLayout.comparisonRows (layout x.2.1))
    (j : Channel) (a : Pos (posWidth x.2.1)) :
    List.Forall₂ (Mask (QuarticNumericGlobalForms.base x)) (comparisonRows x j.val (vectorCode a))
      (rowMaps R (.comparison j a)) := by
  let p := (layout x.2.1).position a
  have repr : nativeCode x.2.1 p = vectorCode a := by
    unfold nativeCode
    exact congrArg vectorCode ((layout x.2.1).position.symm_apply_apply a)
  have first := comparison_mask x space j _ (first_form x fit p)
  have second := comparison_mask x space j _ (second_form x fit p)
  rw [repr] at first second
  unfold rowMaps QuarticNumericSteps.comparisonRows
  rw [std,data_axes x (position_fit x fit)]
  unfold QuarticPrimaryLayout.comparisonRows
  exact .cons first (.cons second (comparison_data x fit space j a _))

end RSGPaper.QuarticNumericComparisonCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 3800

namespace RSGPaper.QuarticNumericAtPoint

open RSGRecognition
open ChartNumericInput
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericSteps
open QuarticNumericStepPositions
open QuarticNumericGlobalForms
open QuarticNumericLocalForms
open QuarticNumericKernelCorrect
open QuarticNumericEnumerations
open QuarticNumericProfile
open QuarticGraphSteps
open QuarticGraphColors
open QuarticProfileKernel
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticEffectiveSteps

variable {x : Config}

private theorem typed_candidates (dirs : ClauseDirections x.2.1) (cs : List (Clause x.2.1))
    (j : Channel) (p : Pos (posWidth x.2.1)) :
    ((candidates (x := x) j p).filter (validBit dirs cs)) =
      (if geometryBit x.2.1 p then [.primary j false p,.primary j true p] else []) ++
        (if vectorCode p=0 then [] else [.comparison j p,.guard j false p,.guard j true p]) := by
  unfold candidates
  cases h : geometryBit x.2.1 p <;> by_cases z : vectorCode p=0 <;> simp [validBit,h,z]

theorem matching (R : Rules (fun _ => posWidth x.2.1) (fun _ => labWidth x.2.1))
    (positionFit : PositionFits x) (labelFit : LabelSpaceFits x) (fit : LabFits x)
    (high_eq : R.high = fun _ => QuarticPrimaryLayout.high (layout x.2.1))
    (compare_eq : R.comparisonRows = fun _ => QuarticPrimaryLayout.comparisonRows (layout x.2.1))
    (dirs : ClauseDirections x.2.1) (cs : List (Clause x.2.1))
    (j : Channel) (p : Pos (posWidth x.2.1)) (entries : Bool → List QuarticNumericLocalRows.Entry)
    (rowRead : ∀ copy, List.Forall₂ (Mask (QuarticNumericGlobalForms.base x))
       (guardRows x (factorCode (primary j copy)) (vectorCode p) (entries copy)) (rowMaps R (.guard j copy p))) :
    List.Forall₂ (StepMask (QuarticNumericGlobalForms.base x) R)
      ((candidates (x := x) j p).filter (validBit dirs cs)) (atPosition (x,j.val,entries false,entries true) (vectorCode p)) := by
  let base := QuarticNumericGlobalForms.base x
  let point := vectorCode p
  have geom : geometry x point = geometryBit x.2.1 p := geometry_bit x (native_room x positionFit) p
  have pri (copy : Bool) :
      StepMask base R (.primary j copy p) (posAt x (factorCode (primary j copy)) point,[]) := by
    have encoded := at_factor x positionFit (primary j copy) p
    refine ⟨?_,?_⟩
    · change posAt x (factorCode (primary j copy)) (vectorCode p) =
        vectorCode (QuarticEffectiveChart.flatten (posWidth x.2.1) (primaryGeometry j copy p))
      exact encoded
    · change List.Forall₂ (Mask base) [] []
      exact .nil
  have comp : StepMask base R (.comparison j p) (comparisonPos x j.val point,comparisonRows x j.val point) :=
    ⟨comparison_position x positionFit j p,QuarticNumericComparisonCorrect.rows x fit labelFit R compare_eq j p⟩
  have gu (copy : Bool) :
      StepMask base R (.guard j copy p)
        (guardPosition x (factorCode (primary j copy)) point,guardRows x (factorCode (primary j copy)) point (entries copy)) := by
    refine ⟨?_,rowRead copy⟩
    change guardPosition x (factorCode (primary j copy)) point = vectorCode
      (QuarticEffectiveChart.flatten (posWidth x.2.1) (guard R.high j copy p))
    rw [high_eq]
    exact guard_position x positionFit j copy p
  rw [typed_candidates]
  unfold atPosition
  dsimp only [Prod.fst,Prod.snd]
  change List.Forall₂ (StepMask base R)
    ((if geometryBit x.2.1 p then _ else []) ++ if point=0 then [] else _)
    ((if geometry x point then _ else []) ++ if point=0 then [] else _)
  rw [geom]
  apply pair_append
  · cases geometryBit x.2.1 p
    · exact .nil
    · exact .cons (pri false) (.cons (pri true) .nil)
  · by_cases z : point=0
    · rw [if_pos z,if_pos z]
      exact .nil
    · rw [if_neg z,if_neg z]
      exact .cons comp (.cons (gu false) (.cons (gu true) .nil))

end RSGPaper.QuarticNumericAtPoint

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

theorem points_coded (x : Config) (room : 2^posWidth x.2.1 ≤ x.1.length) :
    points x = (cubes (posWidth x.2.1)).map vectorCode := by
  have fit := Nat.lt_two_pow_self.le.trans room
  unfold points
  rw [QuarticNumericNativeCorrect.position_width,cap_eq _ fit,boundedRange_eq _ room,position_cube_codes]

theorem pair_flatMap_same {A B C : Type} (xs : List A) (rel : B → C → Prop)
    (f : A → List B) (g : A → List C) (each : ∀ a, List.Forall₂ rel (f a) (g a)) :
    List.Forall₂ rel (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons a tail ih => exact pair_append (each a) ih

theorem matched_channel_proved (x : Config) (m : QuarticNumericModel.Model) (data : List RawGuardClause)
    (R : Rules (fun _ => posWidth x.2.1) (fun _ => labWidth x.2.1))
    (positionFit : PositionFits x) (labelFit : LabelSpaceFits x) (fit : LabFits x)
    (room : 2^posWidth x.2.1 ≤ x.1.length)
    (high_eq : R.high = fun _ => QuarticPrimaryLayout.high (QuarticChannelLayout.layout x.2.1))
    (compare_eq : R.comparisonRows = fun _ => QuarticPrimaryLayout.comparisonRows (QuarticChannelLayout.layout x.2.1))
    (dirs : ClauseDirections x.2.1) (cs : List (Clause x.2.1)) (j : Channel)
    (rowRead : ∀ (a : Pos (posWidth x.2.1)) (copy : Bool),
       List.Forall₂ (Mask (QuarticNumericGlobalForms.base x))
         (QuarticNumericSteps.guardRows x (QuarticNumericProfile.factorCode (primary j copy)) (vectorCode a)
           (allEntries ((x,m),j.val,data) copy)) (rowMaps R (.guard j copy a))) :
    List.Forall₂ (StepMask (QuarticNumericGlobalForms.base x) R)
      (channelCandidates x dirs cs j) (channelSteps ((x,m),data) j.val) := by
  let read (copy : Bool) := allEntries ((x,m),j.val,data) copy
  let rel := StepMask (QuarticNumericGlobalForms.base x) R
  let f (a : Pos (posWidth x.2.1)) :=
    (QuarticNumericAtPoint.candidates (x := x) j a).filter (validBit dirs cs)
  let g (a : Pos (posWidth x.2.1)) :=
    atPosition (x,j.val,read false,read true) (vectorCode a)
  have point (a : Pos (posWidth x.2.1)) : List.Forall₂ rel (f a) (g a) :=
    QuarticNumericAtPoint.matching R positionFit labelFit fit high_eq compare_eq dirs cs j a read (rowRead a)
  have code : channelSteps ((x,m),data) j.val = (cubes (posWidth x.2.1)).flatMap g := by
    change ((points x).flatMap (atPosition (x,j.val,read false,read true))) = _
    rw [points_coded x room,List.flatMap_map] <;> rfl
  rw [code]
  exact pair_flatMap_same (cubes (posWidth x.2.1)) rel f g point

end RSGPaper.QuarticNumericStepChannels

end

theorem solution :
∀ (x : RSGPaper.QuarticNumericDirections.Config) (m : RSGPaper.QuarticNumericModel.Model)
  (data : List RSGPaper.QuarticNumericSAT.RawGuardClause)
  (R :
    RSGPaper.QuarticGraphColors.Rules
      (fun (x_1 : RSGPaper.QuarticGraphSteps.Channel) => RSGPaper.QuarticCanonicalProfiles.posWidth x.2.1)
      fun (x_1 : RSGPaper.QuarticGraphSteps.Channel) => RSGPaper.QuarticCanonicalProfiles.labWidth x.2.1),
  RSGPaper.QuarticNumericStepPositions.PositionFits x →
    RSGPaper.QuarticNumericGlobalForms.LabelSpaceFits x →
      RSGPaper.QuarticNumericLocalForms.LabFits x →
        2 ^ RSGPaper.QuarticCanonicalProfiles.posWidth x.2.1 ≤ List.length x.1 →
          (R.high = fun (x_1 : RSGPaper.QuarticGraphSteps.Channel) =>
              RSGPaper.QuarticPrimaryLayout.high (RSGPaper.QuarticChannelLayout.layout x.2.1)) →
            (R.comparisonRows = fun (x_1 : RSGPaper.QuarticGraphSteps.Channel) =>
                RSGPaper.QuarticPrimaryLayout.comparisonRows (RSGPaper.QuarticChannelLayout.layout x.2.1)) →
              ∀ (dirs : RSGPaper.QuarticEffectiveSteps.ClauseDirections x.2.1)
                (cs : List (RSGPaper.QuarticGuardTable.Clause x.2.1)) (j : RSGPaper.QuarticGraphSteps.Channel),
                (∀ (a : RSGPaper.Pos (RSGPaper.QuarticCanonicalProfiles.posWidth x.2.1)) (copy : Bool),
                    List.Forall₂ (RSGPaper.QuarticNumericKernelCorrect.Mask (RSGPaper.QuarticNumericGlobalForms.base x))
                      (RSGPaper.QuarticNumericSteps.guardRows x
                        (RSGPaper.QuarticNumericProfile.factorCode (RSGPaper.QuarticGraphSteps.primary j copy))
                        (RSGPaper.ChartNumericInput.vectorCode a)
                        (RSGPaper.QuarticNumericGuards.allEntries ((x, m), ↑j, data) copy))
                      (RSGPaper.QuarticProfileKernel.rowMaps R (RSGPaper.QuarticGraphColors.Step.guard j copy a))) →
                  List.Forall₂
                    (RSGPaper.QuarticNumericKernelCorrect.StepMask (RSGPaper.QuarticNumericGlobalForms.base x) R)
                    (RSGPaper.QuarticNumericStepChannels.channelCandidates x dirs cs j)
                    (RSGPaper.QuarticNumericSteps.channelSteps ((x, m), data) ↑j) := by
  exact RSGPaper.QuarticNumericStepChannels.matched_channel_proved
#print axioms solution
