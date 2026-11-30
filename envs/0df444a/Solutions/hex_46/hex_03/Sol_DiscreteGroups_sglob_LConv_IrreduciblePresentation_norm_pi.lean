-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.IrreduciblePresentation.norm_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:37:22.090801+00:00
-- url     : https://prove2.me/submissions/5da67739-6a15-4667-858e-4603b9c948b1

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_ce.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrrPre
import Theorems.hex_90.hex_a2.Thm_DiscreteGroups_sglob_LConv_IrreduciblePresentation_pi_iota
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open UniformSpace
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.IrreduciblePresentation
variable {M : Type} [AddCommGroup M] [Module ℂ M]
variable (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (hB : IsPsd B)
variable {G : Type} [Group G] (ρ : Representation ℂ G M)
variable (hinv : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
namespace DiscreteGroups.sglob.LConv.IrreduciblePresentation
theorem _root_.solution (g : G) (y : Hs B hB) : ‖pi B hB ρ hinv g y‖ = ‖y‖ :=
  ind B hB (p := fun y => ‖pi B hB ρ hinv g y‖ = ‖y‖)
    (isClosed_eq (continuous_norm.comp (pi B hB ρ hinv g).continuous) continuous_norm)
    (fun x => by rw [pi_iota, iota_apply, iota_apply, Completion.norm_coe, Completion.norm_coe]; exact norm_rhoP B hB ρ hinv g x) y
end DiscreteGroups.sglob.LConv.IrreduciblePresentation
