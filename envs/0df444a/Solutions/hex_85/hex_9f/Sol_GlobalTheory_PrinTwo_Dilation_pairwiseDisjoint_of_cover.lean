-- Prove2me | solution 1 for GlobalTheory.PrinTwo.Dilation.pairwiseDisjoint_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:00:22.975221+00:00
-- url     : https://prove2.me/submissions/ce553bde-760f-4581-9645-d3c6c4d6f0aa

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
import Theorems.hex_ee.hex_42.Thm_GlobalTheory_PrinTwo_Dilation_ball_disjoint_of_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.Dilation
theorem _root_.solution {s : kˣ} {Q : Finset (Set k)} (hQ : ∀ B ∈ Q, ∃ c : k, B = ball c s) :
    (↑Q : Set (Set k)).PairwiseDisjoint id := by
  intro B hB B' hB' hne
  obtain ⟨c, rfl⟩ := hQ B hB
  obtain ⟨c', rfl⟩ := hQ B' hB'
  exact ball_disjoint_of_ne hne
end GlobalTheory.PrinTwo.Dilation
