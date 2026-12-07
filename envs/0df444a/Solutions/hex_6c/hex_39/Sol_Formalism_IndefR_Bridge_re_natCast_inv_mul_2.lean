-- Prove2me | solution 2 for Formalism.IndefR.Bridge.re_natCast_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:34:36.644329+00:00
-- url     : https://prove2.me/submissions/cc70eaac-4942-4a0d-ae9d-10faeceaf8e9

import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Bridge
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
variable {I : Type} [Fintype I] {y : I → G}
theorem solution (n : ℕ) (z : ℂ) : (((n : ℂ))⁻¹ * z).re = ((n : ℝ))⁻¹ * z.re := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
