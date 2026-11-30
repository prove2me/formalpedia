-- Prove2me | solution 1 for SensitivityHighHeadGuardBridge.high_outdegree_le_guardCount
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:06:31.677078+00:00
-- url     : https://prove2.me/submissions/6cac3599-8414-4b9f-b8b3-320b52b23429

import Definitions.hex_94.hex_ed.Def_Sensitivity214439_Phase0_Solutions_HighHeadGuardBridge
import Definitions.hex_e5.hex_d8.Def_Sensitivity214439_Phase0_Solutions_RankedBooleanConstruction
import Definitions.hex_85.hex_85.Def_Sensitivity214439_Phase0_Solutions_SocketGateConstruction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SensitivityGuardEvents
end SensitivityGuardEvents
namespace SensitivityHighHeadGuardBridge
end SensitivityHighHeadGuardBridge
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction


/-!
The semantic bridge from actual high target sockets to tournament outdegree
budgets. It applies directly to the unary and clustered paired guard families.
Every destination has its own nonempty check, supported only on that row.
-/
open SensitivityHighHeadGuardBridge
open scoped Classical
open SensitivityRankedConstruction SensitivityGuardEvents
set_option autoImplicit false


theorem _root_.solution {V S I Color : Type} {L : ℕ}
    (row : RowFamily I Color L) {guards : GuardFamily V S}
    {arc : V → V → Prop} (idx : GuardIndexing guards arc)
    (H : Finset V) (cutoff : ℕ) (x : ((V × S) × I) → Bool)
    (hhigh : ∀ w ∈ H, ∀ s, passes row cutoff (socketInput x (w,s))) (v : V) :
    (H.filter (arc v)).card ≤ guardCount row guards v cutoff x  := by
  unfold guardCount
  have hm : ∀ w ∈ H.filter (arc v), idx.check v w ∈ (guards v).filter (guardActive row cutoff x) := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨idx.member v w hw.2, ?_⟩
    obtain ⟨sock, hs⟩ := idx.nonempty v w hw.2
    refine ⟨sock, hs, ?_⟩
    have hd := idx.destination v w sock hs
    have := hhigh w hw.1 sock.2
    rw [← hd] at this
    exact this
  refine Finset.card_le_card_of_injOn (fun w => idx.check v w) hm ?_
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_filter] at ha hb
  obtain ⟨sock, hs⟩ := idx.nonempty v a ha.2
  have h1 := idx.destination v a sock hs
  simp only at hab
  rw [hab] at hs
  have h2 := idx.destination v b sock hs
  exact h1.symm.trans h2


