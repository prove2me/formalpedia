-- Prove2me | solution 1 for Formalism.IndefR.Bridge.adForms_fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:49:26.305487+00:00
-- url     : https://prove2.me/submissions/807ea9d5-cd9e-4d7b-8276-8d668e4bac27

import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
import Theorems.hex_2a.hex_11.Thm_Formalism_IndefR_Bridge_adEval_injective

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
namespace Formalism.IndefR.Bridge
theorem _root_.solution (hy : IsReps ι J y) [FiniteDimensional ℂ W] :
    FiniteDimensional ℂ (AdForms ι ρ J χ) := FiniteDimensional.of_injective (adEval (ι := ι) (ρ := ρ) (χ := χ) y) (adEval_injective hy)
end Formalism.IndefR.Bridge
