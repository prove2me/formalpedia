-- Prove2me | solution 1 for GlobalTheory.HeckeIso.rho_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:49:52.618225+00:00
-- url     : https://prove2.me/submissions/b091434e-acb4-44cf-ac6a-f70c8fb6312c

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeIso
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {ρ : G →* Module.End ℂ V}
namespace GlobalTheory.HeckeIso
theorem _root_.solution (g h : G) (x : V) : ρ (g * h) x = ρ g (ρ h x) := by rw [map_mul]; rfl
end GlobalTheory.HeckeIso
