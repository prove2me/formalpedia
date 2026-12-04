-- Prove2me | solution 1 for GlobalTheory.DiscreteSum.IsDiscreteSum.disc_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:09:21.754401+00:00
-- url     : https://prove2.me/submissions/e240a10e-c95e-4d99-9c25-d88ad19b7010

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Theorems.hex_97.hex_a3.Thm_GlobalTheory_DiscreteSum_eq_zero_of_isHilbertSum
import Theorems.hex_2a.hex_39.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_completeSpace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult Filter ContinuousLinearMap Module.End
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.DiscreteSum
variable {G K H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ρ : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)} {W : Submodule ℂ K}
namespace GlobalTheory.DiscreteSum
namespace IsDiscreteSum
theorem _root_.solution (h : IsDiscreteSum ρ) : disc ρ = ⊤ := by
  obtain ⟨ι, W, hW, hs⟩ := h.1
  have := (isSubrep_disc (π := ρ)).completeSpace
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  exact fun x hx => eq_zero_of_isHilbertSum hs fun i y hy => hx y ((hW i).le_disc hy)
end IsDiscreteSum
end GlobalTheory.DiscreteSum
