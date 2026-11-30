-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_inv_ee19d30ac963
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:55:34.569131+00:00
-- url     : https://prove2.me/submissions/da044fd9-9185-495c-9c45-f3b93519e1a5

import Mathlib
import Definitions.hex_a4.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShareBound
import Definitions.hex_73.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShareCore
import Definitions.hex_d4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShare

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
    (hu : HolomorphicAlong z u) (h0 : ∀ p, u p ≠ 0) : HolomorphicAlong z (fun p => (u p)⁻¹) := by
  intro p
  obtain ⟨e, hp, hz, han⟩ := hu p
  exact ⟨e, hp, hz, fun x hx => (han x hx).inv (h0 _)⟩
end HolomorphicAlong
end GroundTheory.Heights₂.Heights.EffectiveHS
