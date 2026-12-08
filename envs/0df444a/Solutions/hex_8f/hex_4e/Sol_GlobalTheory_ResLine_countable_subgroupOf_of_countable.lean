-- Prove2me | solution 1 for GlobalTheory.ResLine.countable_subgroupOf_of_countable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T17:07:49.101584+00:00
-- url     : https://prove2.me/submissions/e47bb2a2-4a68-46b2-9ad3-373d14c5eb73

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_d9.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularAndLintegralUnfoldOfLatticeStatement
import Definitions.hex_23.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralConjEqOfSemidirectLatticeDatumStatement
import Definitions.hex_57.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralTwoStepUnfoldingSemidirectLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.ResLine
open scoped ENNReal
open GlobalTheory GlobalTheory.ResLine
namespace GlobalTheory.ResLine
theorem _root_.solution {G : Type} [Group G] (Λ M : Subgroup G) [Countable Λ] :
    Countable (Λ.subgroupOf M) := by
  refine Function.Injective.countable (f := fun δ : Λ.subgroupOf M => (⟨δ.1.1, δ.2⟩ : Λ)) ?_
  intro a b h
  exact Subtype.ext (Subtype.ext (congrArg (fun l : Λ => (l : G)) h))
end GlobalTheory.ResLine
