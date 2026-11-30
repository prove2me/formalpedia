-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_continuous_a45416bcb04d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:43:26.650374+00:00
-- url     : https://prove2.me/submissions/228aae5c-4655-4269-8b88-60cdc5650ef0

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_73.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShareCore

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
open Filter Topology
noncomputable section
variable {n : ℕ} {MS : Type} [TopologicalSpace MS]
namespace GroundTheory.Heights₂.Heights.EffectiveHS
namespace HolomorphicAlong
theorem _root_.solution {z : MS → (Fin n → ℂ)} {u : MS → ℂ}
    (hu : HolomorphicAlong z u) : Continuous u := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨e, hp, -, han⟩ := hu p
  have hc : ContinuousAt ((u ∘ e.symm) ∘ e) p :=
    (han (e p) (e.map_source hp)).continuousAt.comp (e.continuousAt hp)
  refine hc.congr ?_
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  simp [e.left_inv hq]
end HolomorphicAlong
end GroundTheory.Heights₂.Heights.EffectiveHS
