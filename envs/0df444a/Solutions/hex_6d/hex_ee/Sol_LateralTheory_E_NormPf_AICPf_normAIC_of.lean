-- Prove2me | solution 1 for LateralTheory.E.NormPf.AICPf.normAIC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:03:28.70725+00:00
-- url     : https://prove2.me/submissions/65067649-a7be-425c-bf1a-ffbdbb98d0e7

import Definitions.hex_6a.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_OpenPf
import Definitions.hex_36.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_AlgClosedOfAic
import Definitions.hex_97.hex_ce.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_NormAICOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.NormPf LateralTheory.E.NormPf.AICPf
namespace LateralTheory.E.NormPf.AICPf
theorem _root_.solution (ha : AffAIC) (hl : LocAIC) : NormAIC := by
  intro K _ _ W g _ _
  refine ⟨inferInstance, ?_⟩
  have := hl g.normalization ?_
  · exact this.2
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g.fromNormalization x)) isOpen_univ
  exact ⟨g.fromNormalization ⁻¹ᵁ U, hxU, hU.preimage _, ha K g U hU⟩
end LateralTheory.E.NormPf.AICPf
