-- Prove2me | solution 1 for GlobalTheory.T.maximal_ideal_membership_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:48:24.337256+00:00
-- url     : https://prove2.me/submissions/527b7428-3e9b-4cd6-bbc0-67a9f538bbda

import Mathlib
import Definitions.hex_c8.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MaximalIdealMembershipOfLocal
import Mathlib
import Definitions.hex_96.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MaximalIdealMembershipOfLocalStatement
import Theorems.hex_9a.hex_18.Thm_GlobalTheory_CompanionTheory_IntegralClosureLocal_mem_maximal_iff_not_inv_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] (R : Subring K) [IsLocalRing R] (P : Ideal (integralClosure R K).toSubring), P.IsMaximal → ∀ (t : (integralClosure R K).toSubring), (t : K) ∈ R → (t ∈ P ↔ ¬ ((t : K) ≠ 0 ∧ (t : K)⁻¹ ∈ R)) := by
  first | exact @GlobalTheory.CompanionTheory.IntegralClosureLocal.mem_maximal_iff_not_inv_mem | exact GlobalTheory.CompanionTheory.IntegralClosureLocal.mem_maximal_iff_not_inv_mem | (intros; apply GlobalTheory.CompanionTheory.IntegralClosureLocal.mem_maximal_iff_not_inv_mem <;> assumption)
end _root_.GlobalTheory.T
