-- Prove2me | solution 1 for GlobalTheory.DiscreteSum.EnoughCompact.isDiscreteSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:33:41.89443+00:00
-- url     : https://prove2.me/submissions/46e9a164-d657-4e2c-b705-4fcf8861e7ce

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Theorems.hex_7c.hex_43.Thm_GlobalTheory_DiscreteSum_EnoughCompact_exists_irred_le
import Theorems.hex_85.hex_0d.Thm_GlobalTheory_DiscreteSum_exists_isHilbertSum
import Theorems.hex_34.hex_32.Thm_GlobalTheory_DiscreteSum_EnoughCompact_multIn_lt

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
namespace EnoughCompact
theorem _root_.solution (hρ : IsUnitaryRep ρ) (h : EnoughCompact ρ) : IsDiscreteSum ρ :=
  ⟨exists_isHilbertSum hρ fun _ => h.exists_irred_le hρ, fun R => h.multIn_lt hρ R.isIrr⟩
end EnoughCompact
end GlobalTheory.DiscreteSum
