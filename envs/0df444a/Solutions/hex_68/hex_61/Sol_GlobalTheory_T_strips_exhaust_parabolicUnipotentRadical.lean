-- Prove2me | solution 1 for GlobalTheory.T.strips_exhaust_parabolicUnipotentRadical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:46:06.066656+00:00
-- url     : https://prove2.me/submissions/6ab5f8de-9fae-40a4-bf8b-065629a9be8e

import Mathlib
import Definitions.hex_34.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StripsExhaustParabolicUnipotentRadical
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_59.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StripsExhaustParabolicUnipotentRadicalStatement
import Theorems.hex_37.hex_64.Thm_GlobalTheory_PsType_strip_exhaust


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (ψ : Fin (r + t) → kˣ →* ℂˣ) (ϖ : k), (∀ i, IsSmoothChar (ψ i)) → ϖ ≠ 0 → valuation k ϖ < 1 → (∀ x : k, valuation k x < 1 → valuation k x ≤ valuation k ϖ) → ∀ y ∈ unipRad k (two (stdSum (rfl : r + t = r + t))), ∃ m, y ∈ strip ψ r ϖ m := by
  first | exact @GlobalTheory.PsType.strip_exhaust | exact GlobalTheory.PsType.strip_exhaust | (intros; apply GlobalTheory.PsType.strip_exhaust <;> assumption)
end _root_.GlobalTheory.T
