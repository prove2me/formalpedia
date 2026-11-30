-- Prove2me | solution 1 for SensitivityMarkedSocketPopulation.candidate_marker_partition
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:09:54.967863+00:00
-- url     : https://prove2.me/submissions/c3496f7b-2f44-43f8-964d-cfe32247a579

import Definitions.hex_4c.hex_49.Def_Sensitivity214439_PairedSemantic_Solutions_HighHeadGuardBridge
import Definitions.hex_9e.hex_af.Def_Sensitivity214439_PairedSemantic_Solutions_MarkedSocketPopulation
import Definitions.hex_e5.hex_d8.Def_Sensitivity214439_Phase0_Solutions_RankedBooleanConstruction
import Definitions.hex_6e.hex_12.Def_Sensitivity214439_Phase0_Solutions_TournamentGuardCoverage
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Fin
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace SensitivityActiveSocketGeometry
end SensitivityActiveSocketGeometry
namespace SensitivityActiveSocketPopulation
end SensitivityActiveSocketPopulation
namespace SensitivityGraphPopulation
end SensitivityGraphPopulation
namespace SensitivityHighHeadGuardBridge
end SensitivityHighHeadGuardBridge
namespace SensitivityMarkedSocketPopulation
end SensitivityMarkedSocketPopulation
namespace SensitivityPseudoforest
end SensitivityPseudoforest
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction


/-! Exact marker incidences and clean dominated candidate populations. -/
open SensitivityMarkedSocketPopulation
open scoped Classical BigOperators
open SensitivityRankedConstruction SensitivityHighHeadGuardBridge
open SensitivityActiveSocketGeometry SensitivityActiveSocketPopulation
open SensitivityGraphPopulation SensitivityPseudoforest
set_option autoImplicit false
variable {V S M B I Color : Type} {L : ℕ}


theorem _root_.solution
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (hcovers : CoversPairs (pairedArc macroArc internalArc))
    (candidates : Finset (M × B)) (cutoff : ℕ)
    (x : (((M × B) × Bool) × I) → Bool) (marker : M × B) (hmarker : marker ∉ candidates) :
    candidates.card ≤
      (cleanCandidates row macroArc label internalArc candidates cutoff x marker).card +
      (candidates.filter fun v => pairedArc macroArc internalArc v marker).card +
      (failedIntoCandidates row macroArc label internalArc candidates cutoff x marker).card  := by
  refine le_trans (Finset.card_le_card (t := cleanCandidates row macroArc label internalArc candidates cutoff x marker ∪
      (candidates.filter fun v => pairedArc macroArc internalArc v marker) ∪
      failedIntoCandidates row macroArc label internalArc candidates cutoff x marker) ?_)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  intro v hv
  have hne : marker ≠ v := fun e => hmarker (e ▸ hv)
  simp only [Finset.mem_union, cleanCandidates, failedIntoCandidates, Finset.mem_filter]
  rcases hcovers marker v hne with h | h
  · by_cases ha : guardActive row cutoff x (pairedCheck label marker v)
    · exact Or.inr ⟨hv, h, ha⟩
    · exact Or.inl (Or.inl ⟨hv, h, ha⟩)
  · exact Or.inl (Or.inr ⟨hv, h⟩)


