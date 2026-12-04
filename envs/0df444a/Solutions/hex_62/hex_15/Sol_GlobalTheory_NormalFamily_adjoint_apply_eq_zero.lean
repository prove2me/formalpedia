-- Prove2me | solution 1 for GlobalTheory.NormalFamily.adjoint_apply_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:45:29.605567+00:00
-- url     : https://prove2.me/submissions/bef69222-b69b-4255-b3a2-0f00d805f882

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory
open GlobalTheory.NormalFamily
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
namespace GlobalTheory.NormalFamily
theorem _root_.solution {S : Module.End ℂ E} (h : Commute S (LinearMap.adjoint S)) {v : E}
    (hv : S v = 0) : LinearMap.adjoint S v = 0 := by
  have e : S (LinearMap.adjoint S v) = LinearMap.adjoint S (S v) := LinearMap.congr_fun h.eq v
  rw [← inner_self_eq_zero (𝕜 := ℂ), LinearMap.adjoint_inner_right, e, hv, map_zero, inner_zero_left]
end GlobalTheory.NormalFamily
