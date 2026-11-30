-- Prove2me | solution 1 for SensitivityActualMacroPartition.incoming_level_agrees
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:06:16.850868+00:00
-- url     : https://prove2.me/submissions/cc017677-3272-46d8-ba12-a5d3308f6c1c

import Definitions.hex_0c.hex_2e.Def_Sensitivity214439_PairedSemantic_Solutions_ActualMacroPartition
import Definitions.hex_8f.hex_31.Def_Sensitivity214439_PairedSemantic_Solutions_FiniteHeadReindexing
import Definitions.hex_f8.hex_82.Def_Sensitivity214439_PairedSemantic_Solutions_MacroIncomingHeads
import Definitions.hex_35.hex_97.Def_Sensitivity214439_PairedSemantic_Solutions_MacroPartitionModel
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace SensitivityActualMacroPartition
end SensitivityActualMacroPartition
namespace SensitivityFiniteHeadReindexing
end SensitivityFiniteHeadReindexing
namespace SensitivityGuardEvents
end SensitivityGuardEvents
namespace SensitivityHighHeadGuardBridge
end SensitivityHighHeadGuardBridge
namespace SensitivityIndexedGuardResiduals
end SensitivityIndexedGuardResiduals
namespace SensitivityMacroConvertedIncidences
end SensitivityMacroConvertedIncidences
namespace SensitivityMacroPartitionModel
end SensitivityMacroPartitionModel
namespace SensitivityMarkerResidualPartition
end SensitivityMarkerResidualPartition
namespace SensitivityOperativeHeads
end SensitivityOperativeHeads
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction


/-! Actual socket heads give a bounded finite partition model. It preserves
the refined incoming counts and both the raw and compressed converted
incidence counts. -/
open SensitivityActualMacroPartition
open scoped Classical BigOperators
open SensitivityFiniteHeadReindexing SensitivityMacroPartitionModel
open SensitivityRankedConstruction SensitivityGuardEvents SensitivityHighHeadGuardBridge
open SensitivityIndexedGuardResiduals SensitivityOperativeHeads SensitivityMarkerResidualPartition
open SensitivityMacroConvertedIncidences
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {n L : ℕ} {M B I Color : Type}


theorem _root_.solution (head : Fin n → M × B) (G : Finset (M × B))
    (hcover : ∀ v ∈ G, ∃ i, head i = v) (arc : (M × B) → (M × B) → Prop) (w : Fin n) :
    SensitivityMacroPartitionModel.incomingLevel (indexedPartition head) (indexedSet head G) (indexedArc head arc) w =
      SensitivityMacroIncomingHeads.incomingLevel G arc (head w)  := by
  have hroot : ∀ i j : Fin n, rootOf (indexedPartition head) i = rootOf (indexedPartition head) j ↔ (head i).1 = (head j).1 := by
    intro i j
    have e : ∀ k, rootOf (indexedPartition head) k = least (fun i => (head i).1) k := fun k => Fin.ext rfl
    rw [e, e]
    constructor
    · intro h
      have h1 := Finset.min'_mem (fiber (fun i => (head i).1) i) ⟨i, mem_fiber_self _ i⟩
      have h2 := Finset.min'_mem (fiber (fun i => (head i).1) j) ⟨j, mem_fiber_self _ j⟩
      unfold least at h
      rw [h] at h1
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.symm.trans h2
    · intro h
      have : fiber (fun i => (head i).1) i = fiber (fun i => (head i).1) j := by
        unfold fiber; ext k; simp [h]
      unfold least
      simp only [this]
  unfold SensitivityMacroPartitionModel.incomingLevel SensitivityMacroIncomingHeads.incomingLevel
  congr 1
  unfold incomingGroups SensitivityMacroIncomingHeads.incomingMacros
  have key : ∀ (T : Finset (Fin n)), (T.image (rootOf (indexedPartition head))).card = (T.image (fun i => (head i).1)).card := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.image_insert, Finset.image_insert, Finset.card_insert_eq_ite, Finset.card_insert_eq_ite, ih]
      have : rootOf (indexedPartition head) a ∈ T.image (rootOf (indexedPartition head)) ↔ (head a).1 ∈ T.image (fun i => (head i).1) := by
        simp only [Finset.mem_image]
        exact exists_congr (fun k => and_congr_right (fun _ => hroot k a))
      simp only [this]
  rw [key]
  congr 1
  have hI : ∀ i, i ∈ indexedSet head G ↔ head i ∈ G := fun i => by simp [indexedSet]
  ext m
  rw [Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_filter, hI] at hi
    exact ⟨head i, Finset.mem_filter.2 ⟨hi.1, fun e => hi.2.1 ((hroot _ _).2 e), hi.2.2⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rw [Finset.mem_filter] at hv
    obtain ⟨i, rfl⟩ := hcover v hv.1
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_filter, hI]
    exact ⟨hv.1, fun e => hv.2.1 ((hroot _ _).1 e), hv.2.2⟩
