-- Prove2me | solution 1 for GlobalTheory.ResLine.LowerAverage.countable_subgroupOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T06:40:43.725397+00:00
-- url     : https://prove2.me/submissions/1c1326fa-84f4-4c75-8a88-c464563cfb30

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_fd.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularAndLintegralUnfoldOfLattice
import Definitions.hex_1c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectAverageIndicatorLowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.ResLine
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.ResLine GlobalTheory.ResLine.LowerAverage
namespace GlobalTheory.ResLine.LowerAverage
theorem _root_.solution {G : Type} [Group G] (Λ N : Subgroup G) [Countable Λ] :
    Countable (Λ.subgroupOf N) := by
  refine Function.Injective.countable
    (f := fun x : Λ.subgroupOf N => (⟨x.1.1, Subgroup.mem_subgroupOf.1 x.2⟩ : Λ)) ?_
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun z : Λ => (z : G)) h))
end GlobalTheory.ResLine.LowerAverage
