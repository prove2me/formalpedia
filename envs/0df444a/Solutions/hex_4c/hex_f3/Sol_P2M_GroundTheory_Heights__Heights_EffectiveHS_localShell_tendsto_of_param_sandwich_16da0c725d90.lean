-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_tendsto_of_param_sandwich_16da0c725d90
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:00:39.440524+00:00
-- url     : https://prove2.me/submissions/e779f05c-179e-4ada-83d0-bcbece323294

import Mathlib
import Definitions.hex_23.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocalShell
import Definitions.hex_eb.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShellPolar
import Definitions.hex_77.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocalShell

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology
noncomputable section
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution {α : Type*} {l : Filter α} {I : α → ENNReal}
    {lo hi : ℝ → ENNReal} {L : ENNReal} (hlo : Tendsto lo (𝓝[>] 0) (𝓝 L))
    (hhi : Tendsto hi (𝓝[>] 0) (𝓝 L))
    (h : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᶠ x in l, lo τ ≤ I x ∧ I x ≤ hi τ) : Tendsto I l (𝓝 L) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨τ, hτ1, hτ2⟩ := ((hlo.eventually (lt_mem_nhds ha)).and h).exists
    filter_upwards [hτ2] with x hx using lt_of_lt_of_le hτ1 hx.1
  · obtain ⟨τ, hτ1, hτ2⟩ := ((hhi.eventually (gt_mem_nhds ha)).and h).exists
    filter_upwards [hτ2] with x hx using lt_of_le_of_lt hx.2 hτ1
end GroundTheory.Heights₂.Heights.EffectiveHS
