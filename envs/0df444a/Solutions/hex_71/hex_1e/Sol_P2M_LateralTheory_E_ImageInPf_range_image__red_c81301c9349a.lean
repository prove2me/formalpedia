-- Prove2me | solution 1 for P2M_LateralTheory_E_ImageInPf_range_image__red_c81301c9349a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:50.27113+00:00
-- url     : https://prove2.me/submissions/65f39722-fbdf-4f3f-9066-e6949ace7bc7

import Definitions.hex_f5.hex_9a.Def_Development_EtaleCohomology_EtaleSheaves_IsClosedImmersionOfCover
import Definitions.hex_b0.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_ImageInPf
import Theorems.hex_67.hex_bb.Thm_LateralTheory_E_ImageInPf_vanishing_le_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.ImageInPf
namespace LateralTheory.E.ImageInPf
theorem _root_.solution {V Y : Scheme.{0}} [IsReduced V] (γ : V ⟶ Y) :
    Set.range γ.imageι ⊆ closure (Set.range γ) := by
  rw [Scheme.Hom.imageι, Scheme.IdealSheafData.range_subschemeι]
  have := Scheme.IdealSheafData.support_antitone (vanishing_le_ker γ)
  intro y hy
  have h2 := this hy
  exact h2
end LateralTheory.E.ImageInPf
