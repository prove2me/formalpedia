-- Prove2me | solution 1 for RSGPaper.QuarticNumericCompile.steps_poly
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:06:03.295328+00:00
-- url     : https://prove2.me/submissions/5f23f787-e5d7-4eb1-b714-3781bc949ff2

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_cd.hex_33.Thm_RSGPaper_QuarticNumericSteps_steps_poly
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
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Mathlib.Analysis.SpecialFunctions.Log.Base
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

@[fun_prop] theorem multiplyBit_poly : Poly (fun x : Width × ℕ × ℕ × ℕ =>
    multiplyBit x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold multiplyBit
  apply xorSum_poly.comp
  apply Poly.list_map
  · apply xorSum_poly.comp
    apply Poly.list_map <;> fun_prop
  · fun_prop

@[fun_prop] theorem doubleWidth_poly : Poly doubleWidth := by unfold doubleWidth; fun_prop

@[fun_prop] theorem product_poly : Poly (fun x : Width × ℕ × ℕ => product x.1 x.2.1 x.2.2) := by
  unfold product
  apply bits_value_poly.comp
  apply Poly.list_map (f := fun (x : Width × ℕ × ℕ) i => multiplyBit x.1 x.2.1 x.2.2 i)
  · exact multiplyBit_poly.comp (g := fun x : (Width × ℕ × ℕ) × ℕ =>
      (x.1.1,x.1.2.1,x.1.2.2,x.2)) (by fun_prop)
  · fun_prop

@[fun_prop] theorem power_poly : Poly (fun x : Width × ℕ => power x.1 x.2) := by
  unfold power
  exact powerOfTwo_poly.comp parser_take_poly

@[fun_prop] theorem monic_poly : Poly (fun x : Width × ℕ => monic x.1 x.2) := by
  unfold monic
  fun_prop

@[fun_prop] theorem candidateCodes_poly : Poly (fun x : RSGRecognition.Word × Width => candidateCodes x.1 x.2) := by
  unfold candidateCodes
  exact boundedRange_poly.comp (Poly.fst.pair (powerOfTwo_poly.comp Poly.snd))

attribute [local irreducible] product monic

@[fun_prop] theorem noFactors_poly : Poly (fun x : Width × List ℕ × ℕ => noFactors x.1 x.2.1 x.2.2) := by
  unfold noFactors
  let check (x : ((Width × List ℕ × ℕ) × ℕ) × ℕ) :=
    !(decide (product x.1.1.1 x.1.2 x.2 = monic x.1.1.1 x.1.1.2.2))
  have checkPoly : Poly check := by
    unfold check
    apply Poly.bool_not.comp
    exact Poly.nat_eq_comp
      (product_poly.comp (g := fun x : ((Width × List ℕ × ℕ) × ℕ) × ℕ =>
        (x.1.1.1,x.1.2,x.2)) (by fun_prop))
      (monic_poly.comp (g := fun x : ((Width × List ℕ × ℕ) × ℕ) × ℕ =>
        (x.1.1.1,x.1.1.2.2)) (by fun_prop))
  have inner := list_all_poly (p := fun x k => check (x,k)) checkPoly
    (show Poly (fun x : (Width × List ℕ × ℕ) × ℕ => x.1.2.1) from by fun_prop)
  exact list_all_poly (p := fun (x : Width × List ℕ × ℕ) a =>
    x.2.1.all fun b => check ((x,a),b)) inner (by fun_prop)

@[fun_prop] theorem modulus_poly : Poly (fun x : Word × Width => modulus x.1 x.2) := by
  unfold modulus
  have candidates : Poly (fun x : Word × Width => candidateCodes x.1 x.2) := candidateCodes_poly
  have test : Poly (fun x : (Word × Width) × ℕ =>
      noFactors x.1.2 (candidateCodes x.1.1 x.1.2) x.2) :=
    noFactors_poly.comp (g := fun x : (Word × Width) × ℕ =>
      (x.1.2,candidateCodes x.1.1 x.1.2,x.2)) (by fun_prop)
  have first := Poly.list_findIdx (f := fun x a => noFactors x.2 (candidateCodes x.1 x.2) a) test candidates
  have size := Poly.list_length.comp candidates
  exact Poly.ite_prop (Poly.nat_lt_comp first size) first (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)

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

@[fun_prop] theorem read_poly : Poly (fun x : Word × ℕ => read x.1 x.2) := Poly.list_getD false

@[fun_prop] theorem read_comp {A : Type} [Coding A] {xs : A → Word} {i : A → ℕ}
    (hxs : Poly xs) (hi : Poly i) : Poly (fun a => read (xs a) (i a)) := read_poly.comp (hxs.pair hi)

@[fun_prop] theorem toggle_poly : Poly (fun x : Word × Toggle => toggle x.1 x.2.1 x.2.2) := by
  unfold toggle
  apply Poly.list_map (f := fun (x : Word × Toggle) k =>
      if k=x.2.1 then read x.1 k ^^ x.2.2 else read x.1 k)
  · apply Poly.ite_prop
    · fun_prop
    · exact EIGLinearRuntime.xor_poly.comp (g := fun x : (Word × Toggle) × ℕ =>
        (read x.1.1 x.2,x.1.2.2)) (by fun_prop)
    · fun_prop
  · exact indices_poly.comp Poly.fst

theorem toggle_length (xs : Word) (i : ℕ) (bit : Bool) : (toggle xs i bit).length = xs.length := by
  simp [toggle,indices]

private theorem encoded_length (xs : Word) : (encodeList encodeBool xs).length = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [EncodedList.cons_length,ih,List.length_cons]
    change 2*1+1+3*xs.length = 3*(xs.length+1)
    omega

@[fun_prop] theorem toggleAll_poly : Poly (fun x : Word × List Toggle => toggleAll x.1 x.2) := by
  let step := toggle_poly.program.listFoldLinear ((0,false) : Toggle) 0 (by
    intro x y
    change (encodeList encodeBool (toggle x y.1 y.2)).length ≤ (encodeList encodeBool x).length + _
    rw [encoded_length,encoded_length,toggle_length]
    simp)
  exact ⟨((PolyProgram.snd (enc : Word → Word) (enc : List Toggle → Word)).fanout
    (PolyProgram.fst (enc : Word → Word) (enc : List Toggle → Word))).comp step⟩

theorem toggleAll_length (xs : Word) (steps : List Toggle) : (toggleAll xs steps).length = xs.length := by
  induction steps generalizing xs with
  | nil => rfl
  | cons s steps ih =>
    change (toggleAll (toggle xs s.1 s.2) steps).length = _
    rw [ih,toggle_length]

@[fun_prop] theorem shiftSteps_poly :
    Poly (fun x : Width × ℕ × ℕ => shiftSteps x.1 x.2.1 x.2.2) := by
  unfold shiftSteps
  apply Poly.list_map (f := fun (x : Width × ℕ × ℕ) i => (x.2.2-x.1.length+i,x.2.1.testBit i))
  · fun_prop
  · exact indices_poly.comp Poly.fst

@[fun_prop] theorem pass_poly : Poly (fun x : Word × Step => pass x.1 x.2) := by
  unfold pass
  apply Poly.ite
  · fun_prop
  · have toggleHead : Poly (fun x : Word × Step => toggle x.1 x.2.2.2 true) :=
      toggle_poly.comp (g := fun x : Word × Step => (x.1,x.2.2.2,true)) (by fun_prop)
    exact toggleAll_poly.comp (toggleHead.pair (shiftSteps_poly.comp Poly.snd))
  · exact Poly.fst

theorem pass_length (xs : Word) (step : Step) : (pass xs step).length = xs.length := by
  rcases step with ⟨width,lower,degree⟩
  unfold pass
  dsimp only
  split
  · rw [toggleAll_length,toggle_length]
  · rfl

@[fun_prop] theorem reductionSteps_poly : Poly (fun x : Width × ℕ => reductionSteps x.1 x.2) := by
  unfold reductionSteps
  apply Poly.list_map (f := fun (x : Width × ℕ) i => (x.1,x.2,2*x.1.length-1-i))
  · fun_prop
  · exact indices_poly.comp Poly.fst

@[fun_prop] theorem reduce_poly : Poly (fun x : Width × ℕ × Word => reduce x.1 x.2.1 x.2.2) := by
  let step := pass_poly.program.listFoldLinear (([],0,0) : Step) 0 (by
    intro x y
    change (encodeList encodeBool (pass x y)).length ≤ (encodeList encodeBool x).length + _
    rw [encoded_length,encoded_length,pass_length]
    simp)
  have prep : Poly (fun x : Width × ℕ × Word => (reductionSteps x.1 x.2.1,x.2.2)) :=
    (reductionSteps_poly.comp (g := fun x : Width × ℕ × Word => (x.1,x.2.1)) (by fun_prop)).pair
      (Poly.snd.comp Poly.snd)
  exact ⟨prep.program.comp step⟩

@[fun_prop] theorem multiplyMod_poly : Poly (fun x : Width × ℕ × ℕ × ℕ =>
    multiplyMod x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let columns (x : Width × ℕ × ℕ × ℕ) := bits (doubleWidth x.1) (product x.1 x.2.2.1 x.2.2.2)
  have columnsPoly : Poly columns := bits_poly.comp
    ((doubleWidth_poly.comp Poly.fst).pair
      (product_poly.comp (g := fun x : Width × ℕ × ℕ × ℕ => (x.1,x.2.2.1,x.2.2.2)) (by fun_prop)))
  have scratch : Poly (fun x : Width × ℕ × ℕ × ℕ => (x.1,x.2.1,columns x)) :=
    Poly.fst.pair ((Poly.fst.comp Poly.snd).pair columnsPoly)
  have length : Poly (fun x : Width × ℕ × ℕ × ℕ => x.1.length) :=
    Poly.list_length.comp Poly.fst
  exact bits_value_poly.comp (parser_take_poly.comp ((reduce_poly.comp scratch).pair length))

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

abbrev FieldInput := Width × ℕ × ℕ

@[fun_prop] theorem trace_poly : Poly (fun x : FieldInput => trace x.1 x.2.1 x.2.2) := by
  unfold trace
  have unit : Poly (fun x : FieldInput × ℕ => power x.1.1 x.2) :=
    power_poly.comp ((Poly.fst.comp Poly.fst).pair Poly.snd)
  have mul : Poly (fun x : FieldInput × ℕ => multiplyMod x.1.1 x.1.2.1 x.1.2.2 (power x.1.1 x.2)) :=
    multiplyMod_poly.comp ((Poly.fst.comp Poly.fst).pair
      ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair ((Poly.snd.comp (Poly.snd.comp Poly.fst)).pair unit)))
  exact xorSum_poly.comp (Poly.list_map (f := fun (x : FieldInput) i =>
    (multiplyMod x.1 x.2.1 x.2.2 (power x.1 i)).testBit i) (testBit_comp mul Poly.snd) (indices_poly.comp Poly.fst))

end RSGPaper.QuarticNumericFieldOps

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticNumericSAT

open RSGRecognition
open EIGNumericRuntime
open VIGSATParser
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_reverse_poly)

@[fun_prop] theorem addresses_poly : Poly addresses := by
  unfold addresses
  exact Poly.list_indices.comp (g := fun cs : Clauses => cs++cs++cs) (by fun_prop)

@[fun_prop] theorem literal_poly : Poly (fun x : Clauses × ℕ => literal x.1 x.2) := by
  unfold literal
  fun_prop

@[fun_prop] theorem literal_comp {A : Type} [Coding A] {cs : A → Clauses} {i : A → ℕ}
    (pcs : Poly cs) (pi : Poly i) : Poly (fun a => literal (cs a) (i a)) := literal_poly.comp (pcs.pair pi)

@[fun_prop] theorem linked_poly : Poly (fun x : Clauses × ℕ × ℕ => linked x.1 x.2.1 x.2.2) := by
  unfold linked
  have excl : Poly (fun x : Clauses × ℕ × ℕ => (addresses x.1).all
      (fun r => !(decide (x.2.1 < r) && decide (r < x.2.2) &&
        decide ((literal x.1 r).1 = (literal x.1 x.2.1).1)))) :=
    list_all_poly (p := fun (x : Clauses × ℕ × ℕ) r => !(decide (x.2.1 < r) && decide (r < x.2.2) &&
      decide ((literal x.1 r).1 = (literal x.1 x.2.1).1))) (by fun_prop) (addresses_poly.comp Poly.fst)
  exact Poly.bool_and.comp ((show Poly (fun x : Clauses × ℕ × ℕ =>
    decide (x.2.1 < x.2.2) && decide ((literal x.1 x.2.1).1 = (literal x.1 x.2.2).1)) from by fun_prop).pair excl)

@[fun_prop] theorem linked_comp {A : Type} [Coding A] {cs : A → Clauses} {p q : A → ℕ}
    (pcs : Poly cs) (pp : Poly p) (pq : Poly q) : Poly (fun a => linked (cs a) (p a) (q a)) :=
  linked_poly.comp (pcs.pair (pp.pair pq))

@[fun_prop] theorem edges_poly : Poly edges := by
  unfold edges
  exact Poly.list_flatMap (f := fun cs p => ((addresses cs).filter (linked cs p)).map fun q => (p,q))
    (Poly.list_map (f := fun x q => (x.2,q)) (by fun_prop)
      (Poly.list_filter (f := fun x q => linked x.1 x.2 q) (by fun_prop) (addresses_poly.comp Poly.fst)))
    addresses_poly

@[fun_prop] theorem conflict_poly : Poly (fun x : Clauses × ℕ × ℕ => conflict x.1 x.2.1 x.2.2) := by
  unfold conflict
  fun_prop

@[fun_prop] theorem conflict_comp {A : Type} [Coding A] {cs : A → Clauses} {p q : A → ℕ}
    (pcs : Poly cs) (pp : Poly p) (pq : Poly q) : Poly (fun a => conflict (cs a) (p a) (q a)) :=
  conflict_poly.comp (pcs.pair (pp.pair pq))

@[fun_prop] theorem available_poly : Poly (fun x : Clauses × ℕ × Paint × ℕ =>
    available x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold available
  exact list_all_poly (p := fun (x : Clauses × ℕ × Paint × ℕ) (q : ℕ × ℕ) =>
    !(conflict x.1 x.2.1 q.1 && decide (q.2=x.2.2.2)))
    (by fun_prop) (by fun_prop)

theorem choice_lt (cs : Clauses) (p : ℕ) (state : Paint) : choice cs p state < 5 := by
  unfold choice
  dsimp only
  split
  · assumption
  · decide

@[fun_prop] theorem choice_poly : Poly (fun x : Clauses × ℕ × Paint => choice x.1 x.2.1 x.2.2) := by
  unfold choice
  have candidate := Poly.list_findIdx (f := fun (x : Clauses × ℕ × Paint) c => available x.1 x.2.1 x.2.2 c)
    (available_poly.comp (g := fun x : (Clauses × ℕ × Paint) × ℕ => (x.1.1,x.1.2.1,x.1.2.2,x.2)) (by fun_prop))
    (Automatic.Poly.const (List.range 5))
  exact Poly.ite_prop (Poly.nat_lt_comp candidate (Automatic.Poly.const 5)) candidate (Automatic.Poly.const 0)

@[fun_prop] theorem addColor_poly : Poly (fun x : Paint × PaintStep => addColor x.1 x.2) := by
  unfold addColor
  have c : Poly (fun x : Paint × PaintStep => choice x.2.1 x.2.2 x.1) :=
    choice_poly.comp (g := fun x : Paint × PaintStep => (x.2.1,x.2.2,x.1)) (by fun_prop)
  exact Poly.list_cons.comp (((Poly.snd.comp Poly.snd).pair c).pair Poly.fst)

@[fun_prop] theorem colorPlan_poly : Poly colorPlan := by
  unfold colorPlan
  exact Poly.list_map (f := fun cs i => (cs,i)) (by fun_prop) (parser_reverse_poly.comp addresses_poly)

private theorem addColor_size (s : Paint) (step : PaintStep) :
    (enc (addColor s step)).length ≤ (enc s).length+9*(2*(enc step).length+1) := by
  have small := choice_lt step.1 step.2 s
  have codeSize : (choice step.1 step.2 s).bits.length ≤ 3 := by
    rw [Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    exact small.trans (by decide)
  change (encodeList (encodePair Nat.bits Nat.bits) ((step.2,choice step.1 step.2 s)::s)).length ≤
    (encodeList (encodePair Nat.bits Nat.bits) s).length+9*(2*(encodePair (enc : Clauses → Word) Nat.bits step).length+1)
  rw [EncodedList.cons_length,encodePair_length,encodePair_length]
  dsimp only
  omega

@[fun_prop] theorem paint_poly : Poly paint := by
  let step := addColor_poly.program.listFoldLinear (([],0) : PaintStep) 9 addColor_size
  exact ⟨(colorPlan_poly.pair (Automatic.Poly.const ([] : Paint))).program.comp step⟩

@[fun_prop] theorem colorAt_poly : Poly (fun x : Paint × ℕ => colorAt x.1 x.2) := by
  unfold colorAt
  apply Poly.snd.comp (Poly.list_head_comp (0,0) ?_)
  exact Poly.list_filter (f := fun (x : Paint × ℕ) (p : ℕ × ℕ) => decide (p.1=x.2)) (by fun_prop) Poly.fst

@[fun_prop] theorem colorAt_comp {A : Type} [Coding A] {s : A → Paint} {i : A → ℕ}
    (hs : Poly s) (hi : Poly i) : Poly (fun a => colorAt (s a) (i a)) := colorAt_poly.comp (hs.pair hi)

@[fun_prop] theorem codedLiteral_poly : Poly (fun x : Paint × ℕ × Bool => codedLiteral x.1 x.2.1 x.2.2) := by
  unfold codedLiteral
  fun_prop

@[fun_prop] theorem originalClause_poly :
    Poly (fun x : Clauses × Paint × ℕ => originalClause x.1 x.2.1 x.2.2) := by
  unfold originalClause
  apply Poly.list_map (f := fun (x : Clauses × Paint × ℕ) k =>
    codedLiteral x.2.1 (3*x.2.2+k) (!(literal x.1 (3*x.2.2+k)).2))
  · exact codedLiteral_poly.comp (g := fun x : (Clauses × Paint × ℕ) × ℕ =>
      (x.1.2.1,3*x.1.2.2+x.2,!(literal x.1.1 (3*x.1.2.2+x.2)).2)) (by fun_prop)
  · exact Automatic.Poly.const (List.range 3)

@[fun_prop] theorem equalityClauses_poly :
    Poly (fun x : Paint × ℕ × ℕ => equalityClauses x.1 x.2.1 x.2.2) := by
  unfold equalityClauses
  have lit (b : Bool) : Poly (fun x : Paint × ℕ => codedLiteral x.1 x.2 b) :=
    codedLiteral_poly.comp (Poly.fst.pair (Poly.snd.pair (Automatic.Poly.const b)))
  have first (b : Bool) : Poly (fun x : Paint × ℕ × ℕ => codedLiteral x.1 x.2.1 b) :=
    (lit b).comp (Poly.fst.pair (Poly.fst.comp Poly.snd))
  have second (b : Bool) : Poly (fun x : Paint × ℕ × ℕ => codedLiteral x.1 x.2.2 b) :=
    (lit b).comp (Poly.fst.pair (Poly.snd.comp Poly.snd))
  have pair (a b : Bool) : Poly (fun x : Paint × ℕ × ℕ =>
      [codedLiteral x.1 x.2.1 a,codedLiteral x.1 x.2.2 b]) :=
    Poly.list_cons.comp ((first a).pair
      (Poly.list_cons.comp ((second b).pair (Automatic.Poly.const []))))
  exact Poly.list_cons.comp ((pair true false).pair
    (Poly.list_cons.comp ((pair false true).pair (Automatic.Poly.const []))))

@[fun_prop] theorem clauses_poly : Poly clauses := by
  unfold clauses
  have first := Poly.list_map (f := fun cs i => originalClause cs (paint cs) i)
    (originalClause_poly.comp (g := fun x : Clauses × ℕ => (x.1,paint x.1,x.2)) (by fun_prop)) Poly.list_indices
  have second := Poly.list_flatMap (f := fun cs p => equalityClauses (paint cs) p.1 p.2)
    (equalityClauses_poly.comp ((paint_poly.comp Poly.fst).pair Poly.snd)) edges_poly
  exact Poly.list_append.comp (first.pair second)

end RSGPaper.QuarticNumericSAT

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericData

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticCompilerSizes
open QuarticNumericField
open QuarticChannelLayout
open QuarticFiniteIndex
open ChartNumericInput
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem core_poly : Poly (fun x : ℕ × ℕ × ℕ => core x.1 x.2.1 x.2.2) := by unfold core; fun_prop

@[fun_prop] theorem selector_poly : Poly (fun x : ℕ × ℕ => selector x.1 x.2) := by unfold selector; fun_prop

@[fun_prop] theorem aux_poly : Poly (fun x : ℕ × ℕ × ℕ × ℕ => aux x.1 x.2.1 x.2.2.1 x.2.2.2) := by unfold aux; fun_prop

@[fun_prop] theorem firstGroup_poly : Poly firstGroup :=
  Poly.fst.comp (Poly.list_getD_comp (0,1) (Automatic.Poly.const pairEnds) Poly.identity)

@[fun_prop] theorem secondGroup_poly : Poly secondGroup :=
  Poly.snd.comp (Poly.list_getD_comp (0,1) (Automatic.Poly.const pairEnds) Poly.identity)

@[fun_prop] theorem coreWidth_poly : Poly coreWidth := by unfold coreWidth dataWidth; fun_prop

end RSGPaper.QuarticNumericData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticNumericDirections

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticNumericField
open QuarticNumericData
open QuarticCompilerSizes
open QuarticNumericLayout
open QuarticNumericPalette
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem fieldSize_poly : Poly fieldSize := by unfold fieldSize; fun_prop

@[fun_prop] theorem fieldTokens_poly : Poly (fun x : Word × ℕ => fieldTokens x.1 x.2) :=
  parser_take_poly.comp (Poly.fst.pair (fieldSize_poly.comp Poly.snd))

@[fun_prop] theorem config_poly : Poly (fun x : Word × ℕ => config x.1 x.2) := by
  unfold config
  exact Poly.fst.pair (Poly.snd.pair (modulus_poly.comp (Poly.fst.pair fieldTokens_poly)))

end RSGPaper.QuarticNumericDirections

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace RSGPaper.QuarticNumericModel

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open EIGRawCoefficients
open QuarticCompilerSizes
open QuarticNumericField
open QuarticNumericData
open OAI.MetricKMedian.Binary.Automatic
open VIGSATParser (list_all_poly)
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem coreTokens_poly : Poly coreTokens :=
  parser_take_poly.comp (Poly.fst.pair (by fun_prop))

@[fun_prop] theorem tags_poly : Poly tags := by
  unfold tags
  have read (k : ℕ) : Poly (fun n => core n k n) := core_poly.comp
    (Poly.identity.pair ((OAI.MetricKMedian.Binary.Automatic.Poly.const k).pair Poly.identity))
  exact Poly.list_cons.comp ((read 0).pair (Poly.list_cons.comp
    ((read 1).pair (Poly.list_cons.comp ((read 2).pair (OAI.MetricKMedian.Binary.Automatic.Poly.const []))))))

@[fun_prop] theorem support_poly : Poly (fun x : ℕ × FieldTerm => support x.1 x.2) := by
  unfold support
  let A := ℕ × FieldTerm
  have s : Poly (fun x : A => selector x.1 x.2.1) :=
    selector_poly.comp (Poly.fst.pair (Poly.fst.comp Poly.snd))
  have a : Poly (fun x : A => aux x.1 x.2.1 x.2.2.1 x.2.2.2.1) :=
    aux_poly.comp (g := fun x : A => (x.1,x.2.1,x.2.2.1,x.2.2.2.1)) (by (try dsimp [A]); fun_prop)
  have p : Poly (fun x : A => 5-x.2.1) := by (try dsimp [A]); fun_prop
  have l : Poly (fun x : A => core x.1 (firstGroup (5-x.2.1)) x.2.2.2.2.1) :=
    core_poly.comp (Poly.fst.pair ((firstGroup_poly.comp p).pair (show Poly (fun x : A => x.2.2.2.2.1) from Poly.fst.comp (Poly.snd.comp (Poly.snd.comp (Poly.snd.comp Poly.snd))))))
  have r : Poly (fun x : A => core x.1 (secondGroup (5-x.2.1)) x.2.2.2.2.2) :=
    core_poly.comp (Poly.fst.pair ((secondGroup_poly.comp p).pair (show Poly (fun x : A => x.2.2.2.2.2) from Poly.snd.comp (Poly.snd.comp (Poly.snd.comp (Poly.snd.comp Poly.snd))))))
  exact Poly.list_cons.comp (s.pair (Poly.list_cons.comp (a.pair
    (Poly.list_cons.comp (l.pair (Poly.list_cons.comp (r.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const []))))))))

@[fun_prop] theorem coefficient_poly : Poly (fun x : Word × ℕ × FieldTerm => coefficient x.1 x.2.1 x.2.2) := by
  unfold coefficient
  let A := Word × ℕ × FieldTerm
  have width : Poly (fun x : A => x.1) := Poly.fst
  have m : Poly (fun x : A => x.2.1) := Poly.fst.comp Poly.snd
  have unit {f : A → ℕ} (h : Poly f) : Poly (fun x : A => power x.1 (f x)) := power_poly.comp (width.pair h)
  have mul {f g : A → ℕ} (hf : Poly f) (hg : Poly g) :
      Poly (fun x : A => QuarticNumericReduction.multiplyMod x.1 x.2.1 (f x) (g x)) :=
    QuarticNumericReduction.multiplyMod_poly.comp (width.pair (m.pair (hf.pair hg)))
  have a : Poly (fun x : A => power x.1 x.2.2.2.2.1) := unit (by (try dsimp [A]); fun_prop)
  have l : Poly (fun x : A => power x.1 x.2.2.2.2.2.1) := unit (by (try dsimp [A]); fun_prop)
  have r : Poly (fun x : A => power x.1 x.2.2.2.2.2.2) := unit (by (try dsimp [A]); fun_prop)
  have left := Poly.ite_prop (p := fun x : A => x.2.2.2.1=0) (by (try dsimp [A]); fun_prop) l (mul l l)
  exact QuarticNumericFieldOps.trace_poly.comp (width.pair (m.pair (mul (mul a left) r)))

@[fun_prop] theorem coreTriples_poly : Poly coreTriples := by
  unfold coreTriples
  exact VIGNumericVertices.productList_poly Poly.identity
    (VIGNumericVertices.productList_poly Poly.identity Poly.identity)

@[fun_prop] theorem terms_poly : Poly terms := by
  unfold terms
  exact VIGNumericVertices.productList_poly (OAI.MetricKMedian.Binary.Automatic.Poly.const (List.range 6))
    (VIGNumericVertices.productList_poly (OAI.MetricKMedian.Binary.Automatic.Poly.const [0,1])
      (coreTriples_poly.comp (indices_poly.comp coreTokens_poly)))

@[fun_prop] theorem prepared_poly : Poly prepared := by
  unfold prepared
  have width : Poly (fun x : Context × FieldTerm => coreTokens x.1) := coreTokens_poly.comp Poly.fst
  have modCode := modulus_poly.comp ((Poly.fst.comp Poly.fst).pair width)
  have bit := coefficient_poly.comp (width.pair (modCode.pair Poly.snd))
  have coords : Poly (fun x : Context × FieldTerm => support x.1.2 x.2) :=
    support_poly.comp ((Poly.snd.comp Poly.fst).pair Poly.snd)
  have suffix := Poly.list_map (f := fun (x : Context) t =>
    (support x.2 t,coefficient (coreTokens x) (modulus x.1 (coreTokens x)) t)) (coords.pair bit) terms_poly
  exact Poly.list_cons.comp (((tags_poly.comp Poly.snd).pair (OAI.MetricKMedian.Binary.Automatic.Poly.const true)).pair suffix)

end RSGPaper.QuarticNumericModel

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

@[fun_prop] theorem plan_poly : Poly plan := by
  have context := Poly.snd.pair side_poly
  exact ((QuarticNumericDirections.config_poly.comp context).pair (QuarticNumericModel.prepared_poly.comp context)).pair
    (QuarticNumericSAT.clauses_poly.comp parsed_poly)

attribute [local irreducible] plan

@[fun_prop] theorem steps_poly_proved : Poly steps := QuarticNumericSteps.steps_poly.comp plan_poly

attribute [local irreducible] shape

attribute [local irreducible] steps labels base

attribute [local irreducible] coloring kernel

end RSGPaper.QuarticNumericCompile

end

theorem solution :
OAI.MetricKMedian.Binary.Automatic.Poly RSGPaper.QuarticNumericCompile.steps := by
  exact RSGPaper.QuarticNumericCompile.steps_poly_proved
#print axioms solution
