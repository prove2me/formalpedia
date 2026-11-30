-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_BigCorner__rmul_841abe3b2606
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:51:13.963408+00:00
-- url     : https://prove2.me/submissions/7ca39f00-3a0f-49c8-ac7a-dbc97902d3b2

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormalizedMatrixSpan
import Definitions.hex_42.hex_55.Def_Development_EtaleCohomology_DivisorCycles_BigCorner2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.BigCorner₂
open LateralTheory.DivDb
variable {Γ C : Type} [Group Γ] [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.BigCorner₂
theorem _root_.solution (ρ : Γ →* GL (Fin N) C) (g h : Γ) : (ρ (g * h) : Mat C N) = ρ g * ρ h := by simp
end LateralTheory.DivDb.BigCorner₂
