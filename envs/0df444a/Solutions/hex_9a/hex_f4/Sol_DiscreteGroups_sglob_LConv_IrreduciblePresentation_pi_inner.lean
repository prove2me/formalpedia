-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.IrreduciblePresentation.pi_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:49:14.317217+00:00
-- url     : https://prove2.me/submissions/10deb26d-177b-4e5c-b6d6-a2f97d2cbedc

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_ce.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrrPre
import Theorems.hex_46.hex_03.Thm_DiscreteGroups_sglob_LConv_IrreduciblePresentation_norm_pi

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
theorem _root_.solution (g : G) (u v : Hs B hB) : ⟪pi B hB ρ hinv g u, pi B hB ρ hinv g v⟫_ℂ = ⟪u, v⟫_ℂ :=
  let V : Hs B hB →ₗᵢ[ℂ] Hs B hB := { toLinearMap := (pi B hB ρ hinv g : Hs B hB →ₗ[ℂ] Hs B hB), norm_map' := norm_pi B hB ρ hinv g }
  V.inner_map_map u v
end DiscreteGroups.sglob.LConv.IrreduciblePresentation
