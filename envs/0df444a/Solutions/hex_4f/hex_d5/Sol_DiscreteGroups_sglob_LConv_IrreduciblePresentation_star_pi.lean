-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.IrreduciblePresentation.star_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:21:11.299054+00:00
-- url     : https://prove2.me/submissions/b6f0bdf8-70ec-4664-9c3a-a69d56bf8853

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_ce.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrrPre
import Theorems.hex_41.hex_96.Thm_DiscreteGroups_sglob_LConv_IrreduciblePresentation_inner_left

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
theorem _root_.solution (g : G) : star (pi B hB ρ hinv g) = pi B hB ρ hinv g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  rw [inner_left B hB ρ hinv g⁻¹, inv_inv]
end DiscreteGroups.sglob.LConv.IrreduciblePresentation
