-- Prove2me | solution 1 for SensitivityMacroConvertedIncidences.external_converted_eq_common
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:21:35.395414+00:00
-- url     : https://prove2.me/submissions/e5aa55f1-2bf8-433b-a8a1-2b1ee1bf01de

import Definitions.hex_4c.hex_49.Def_Sensitivity214439_PairedSemantic_Solutions_HighHeadGuardBridge
import Definitions.hex_b3.hex_ea.Def_Sensitivity214439_PairedSemantic_Solutions_IndexedGuardResiduals
import Definitions.hex_af.hex_b9.Def_Sensitivity214439_PairedSemantic_Solutions_MacroConvertedIncidences
import Definitions.hex_33.hex_63.Def_Sensitivity214439_PairedSemantic_Solutions_MarkerResidualPartition
import Definitions.hex_17.hex_9d.Def_Sensitivity214439_PairedSemantic_Solutions_TournamentSocketGuards
import Definitions.hex_e5.hex_d8.Def_Sensitivity214439_Phase0_Solutions_RankedBooleanConstruction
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

namespace SensitivityGuardEvents
end SensitivityGuardEvents
namespace SensitivityHighHeadGuardBridge
end SensitivityHighHeadGuardBridge
namespace SensitivityIndexedGuardResiduals
end SensitivityIndexedGuardResiduals
namespace SensitivityMacroConvertedIncidences
end SensitivityMacroConvertedIncidences
namespace SensitivityMarkerResidualPartition
end SensitivityMarkerResidualPartition
namespace SensitivityOperativeHeads
end SensitivityOperativeHeads
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction


/-! Equal checks from one source macro have a common set of converted
external destinations. Its size is the `counts_u` variable used by the
finite guard partition, while the original incidence sum stays separate. -/
open SensitivityMacroConvertedIncidences
open scoped Classical BigOperators
open SensitivityRankedConstruction SensitivityGuardEvents SensitivityHighHeadGuardBridge
open SensitivityIndexedGuardResiduals SensitivityOperativeHeads SensitivityMarkerResidualPartition
set_option autoImplicit false
variable {M B I Color : Type} {L : ℕ}


theorem _root_.solution [Fintype M] [Fintype B]
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (H low : Finset (M × B)) (hdisjoint : Disjoint low H) (cutoff : ℕ)
    (x : (((M × B) × Bool) × I) → Bool) (v : M × B) :
    (converted (outsideDestinations row (pairedIndexing macroArc label internalArc) H v cutoff x)
      low).filter (fun w => w.1 ≠ v.1) = commonDestinations row macroArc label low cutoff x v.1  := by
  classical
  ext w
  unfold converted outsideDestinations positiveDestinations commonDestinations
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hc : (pairedIndexing macroArc label internalArc).check v w = pairedCheck label v w := rfl
  rw [hc]
  constructor
  · rintro ⟨⟨⟨⟨harc, hact⟩, _⟩, hlow⟩, hne⟩
    have hm : macroArc v.1 w.1 := by
      rcases harc with h | h
      · exact h.2
      · exact absurd h.1 hne
    refine ⟨hlow, hne, hm, ?_⟩
    obtain ⟨s, hs, hp⟩ := hact
    unfold pairedCheck at hs
    rw [if_neg hne, Finset.mem_singleton] at hs
    rw [hs] at hp
    exact hp
  · rintro ⟨hlow, hne, hm, hp⟩
    refine ⟨⟨⟨⟨Or.inl ⟨hne, hm⟩, (w, label v.1 w.1), ?_, hp⟩, ?_⟩, hlow⟩, hne⟩
    · unfold pairedCheck
      rw [if_neg hne, Finset.mem_singleton]
    · exact Finset.disjoint_left.1 hdisjoint hlow


