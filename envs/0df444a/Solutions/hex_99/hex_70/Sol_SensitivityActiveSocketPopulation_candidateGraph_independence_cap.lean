-- Prove2me | solution 1 for SensitivityActiveSocketPopulation.candidateGraph_independence_cap
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:08:20.458222+00:00
-- url     : https://prove2.me/submissions/b40fbcf2-bfd9-48c6-b295-052a2a55511f

import Definitions.hex_02.hex_28.Def_Sensitivity214439_PairedSemantic_Solutions_ActiveSocketMacroGeometry
import Definitions.hex_ec.hex_d5.Def_Sensitivity214439_PairedSemantic_Solutions_ActiveSocketPopulation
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
namespace SensitivityPseudoforest
end SensitivityPseudoforest
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction


/-! Population inequalities with actual positive-socket and guard-count premises. -/
open SensitivityActiveSocketPopulation
open scoped Classical BigOperators
open SensitivityRankedConstruction SensitivityHighHeadGuardBridge
open SensitivityActiveSocketGeometry SensitivityGraphPopulation SensitivityPseudoforest
set_option autoImplicit false
variable {V M B I Color : Type} {L : ℕ}


theorem _root_.solution
    (arc : M → M → Prop) (label : M → M → Bool) (active : M × B → Bool)
    (s : Finset (M × B)) (alpha : ℕ)
    (hcap : ∀ t ⊆ s, Independent arc label active t → t.card ≤ alpha) :
    ∀ vertices : Finset s, (candidateGraph arc label active s).IsIndepSet vertices →
      vertices.card ≤ alpha  := by
  intro vertices h
  have : vertices.card = (vertices.map (Function.Embedding.subtype _)).card := (Finset.card_map _).symm
  rw [this]
  apply hcap
  · intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hv
    exact a.2
  · intro v hv w hw hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hw
    have hne : a ≠ b := fun e => hc.1 (by rw [e])
    exact h ha hb hne hc


