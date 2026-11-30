-- Prove2me | solution 1 for RSGPaper.QuarticNumericTripleLists.fixed
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:28:52.594443+00:00
-- url     : https://prove2.me/submissions/acb1c915-0c26-4ec7-aa34-d0ce2a3ebf86

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_ad.hex_60.Thm_RSGPaper_QuarticNumericTripleCorrect_triple_exact
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib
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

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime
open RSGPaper.VIGSATParser (bits_poly)

theorem finRange_vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i left right
    simp

end RSGPaper.EIGNumericRuntime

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

theorem real_exact (s : ℕ) (d : DataIndex s) :
    isReal s (dataIndex s d).val = true ↔ QuarticFreeEntries.IsReal d := by
  rcases d with ⟨g,i⟩|p|⟨p,b,i⟩
  · rw [index_core]
    have m : core s g.val i.val % (s+1) = i.val := by
      rw [core,Nat.mul_comm g.val,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt i.isLt]
    simp [isReal,m,core_small,QuarticFreeEntries.IsReal]
  · change isReal s (dataIndex s (QuarticChannelLayout.selector p)).val = true ↔ False
    rw [index_selector]
    simp [isReal,QuarticNumericData.selector]
  · change isReal s (dataIndex s (auxiliary p b i)).val = true ↔ False
    rw [index_aux]
    have h : ¬ aux s (pairIndex p).val b.toNat i.val < 4*(s+1) := by unfold aux; omega
    simp [isReal,h]

end RSGPaper.QuarticNumericDataCorrect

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
open QuarticChannelLayout
open QuarticCompilerSizes
open QuarticCanonicalProfiles

theorem native_fit (x : Config) (room : Room x) : firstWidth x.2.1 ≤ x.1.length := by
  apply le_trans _ room
  unfold posWidth positionWidth
  omega

theorem data_fit (x : Config) (room : Room x) : dataWidth x.2.1 ≤ x.1.length := by
  apply le_trans _ (native_fit x room)
  unfold firstWidth nativeWidth fieldWidth
  omega

end RSGPaper.QuarticNumericNativeCorrect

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

theorem data_named (x : Config) (room : Room x) :
    QuarticNumericLocalRows.dataIndices x =
      (QuarticGuardEntries.dataIndices x.2.1).map (fun j => (QuarticSliceCoefficients.index x.2.1 j).val) := by
  rw [data_axes x room,QuarticGuardEntries.dataIndices,List.map_map]
  apply List.map_congr_left
  intro i _
  simp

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
set_option maxHeartbeats 2050000

namespace RSGPaper.QuarticNumericLocalForms

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericNativeCorrect
open QuarticNumericDirections
open QuarticNumericNative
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

end RSGPaper.QuarticNumericLocalForms

end

section

set_option autoImplicit false
set_option maxHeartbeats 1950000

namespace RSGPaper.QuarticNumericTripleLists

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericNativeCorrect
open QuarticNumericLocalForms
open QuarticNumericEnumerations
open QuarticNumericTripleCorrect
open QuarticNumericGuards
open QuarticNumericCouplers
open QuarticChannelLayout
open QuarticGuardTable
open QuarticGuardEntries
open QuarticNumericDataCorrect
open QuarticGraphSteps

private theorem accepts_triple (s : ℕ) (i j k : DataIndex s) :
    tripleAllowed s (QuarticSliceCoefficients.index s i).val (QuarticSliceCoefficients.index s j).val
      (QuarticSliceCoefficients.index s k).val = true ↔
    ¬QuarticFreeEntries.IsReal i ∧ dataGroup i≠dataGroup j ∧ dataGroup i≠dataGroup k ∧ dataGroup j≠dataGroup k := by
  rw [QuarticSliceCoefficients.index_is_effective]
  simp only [tripleAllowed,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not,group_read,
    Fin.val_inj]
  constructor
  · rintro ⟨real,⟨ij,ik⟩,jk⟩
    exact ⟨fun hi => Bool.noConfusion (real.symm.trans ((real_exact s i).mpr hi)),ij,ik,jk⟩
  · rintro ⟨real,ij,ik,jk⟩
    exact ⟨Bool.eq_false_iff.mpr (fun h => real ((real_exact s i).mp h)),⟨ij,ik⟩,jk⟩

theorem fixed_proved (fuel : Word) (s : ℕ) (field : FieldRoom fuel s)
    (model : 2^(s+1) ≤ fuel.length) (fit : LabFits (config fuel s))
    (cs : List (Clause s)) (j : Channel) (copy : Bool) :
    List.Forall₂ EncodesEntry
      (triples (config fuel s,QuarticNumericModel.prepared (fuel,s)))
      (QuarticGuardDataEntries.fixed cs j copy (QuarticEffectiveModel.triple (side := s))
        (QuarticEffectiveModel.triple_correct s)) := by
  let x := config fuel s
  let c (i : DataIndex s) := (QuarticSliceCoefficients.index s i).val
  let dd := QuarticGuardEntries.dataIndices s
  let coordinates (t : DataIndex s × DataIndex s × DataIndex s) : ℕ × ℕ × ℕ :=
    (c t.1,c t.2.1,c t.2.2)
  have read : QuarticNumericLocalRows.dataIndices x = dd.map c := data_named x (position_fit x fit)
  unfold triples filterEntries QuarticGuardDataEntries.fixed
  dsimp only
  rw [read,product_codes,product_codes]
  apply selected_pair (QuarticGuardEntries.pairs dd (QuarticGuardEntries.pairs dd dd)) coordinates
  · rintro ⟨i,j,k⟩
    exact accepts_triple s i j k
  · rintro ⟨i,q,k⟩ ⟨real,ij,ik,jk⟩
    let raw := triple (config fuel s,QuarticNumericModel.prepared (fuel,s)) (c i) (c q) (c k)
    have trace : QuarticEffectiveModel.triple i q k = tripleRecord i q k :=
      congrFun (congrFun (congrFun (QuarticEffectiveModel.triple_correct s) i) q) k
    have verified := triple_exact fuel s field model fit (cs := cs) (ch := j) (copy := copy)
      i q k real ij ik jk
    refine ⟨verified.1,?_,?_⟩
    · change Coefficients s raw.2.1 (QuarticEffectiveModel.triple i q k).1
      exact (congrArg (fun t : NativeRow s => Coefficients s raw.2.1 t.1) trace).mpr verified.2.1
    · change raw.2.2 = EIGSiteChecks.toBool (QuarticEffectiveModel.triple i q k).2
      exact verified.2.2.trans (congrArg (fun t : NativeRow s => EIGSiteChecks.toBool t.2) trace).symm

end RSGPaper.QuarticNumericTripleLists

end

theorem solution :
∀ (fuel : RSGRecognition.Word) (s : ℕ),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    2 ^ (s + 1) ≤ List.length fuel →
      RSGPaper.QuarticNumericLocalForms.LabFits (RSGPaper.QuarticNumericDirections.config fuel s) →
        ∀ (cs : List (RSGPaper.QuarticGuardTable.Clause s)) (j : RSGPaper.QuarticGraphSteps.Channel) (copy : Bool),
          List.Forall₂ RSGPaper.QuarticNumericLocalForms.EncodesEntry
            (RSGPaper.QuarticNumericGuards.triples
              (RSGPaper.QuarticNumericDirections.config fuel s, RSGPaper.QuarticNumericModel.prepared (fuel, s)))
            (RSGPaper.QuarticGuardDataEntries.fixed cs j copy RSGPaper.QuarticEffectiveModel.triple
              (RSGPaper.QuarticEffectiveModel.triple_correct s)) := by
  exact RSGPaper.QuarticNumericTripleLists.fixed_proved
#print axioms solution
