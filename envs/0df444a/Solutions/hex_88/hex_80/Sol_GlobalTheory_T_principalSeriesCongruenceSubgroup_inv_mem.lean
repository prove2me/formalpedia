-- Prove2me | solution 1 for GlobalTheory.T.principalSeriesCongruenceSubgroup_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:20:38.625499+00:00
-- url     : https://prove2.me/submissions/e15a79c2-ab57-4eb4-a042-81db033e748b

import Mathlib
import Definitions.hex_cd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupInvMem
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupInvMemStatement
import Theorems.hex_a5.hex_c1.Thm_GlobalTheory_PsType_grp_inv_mem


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ), Ordered ψ → ∀ a ∈ grp ψ, a⁻¹ ∈ grp ψ := by
  first | exact @GlobalTheory.PsType.grp_inv_mem | exact GlobalTheory.PsType.grp_inv_mem | (intros; apply GlobalTheory.PsType.grp_inv_mem <;> assumption)
end _root_.GlobalTheory.T
