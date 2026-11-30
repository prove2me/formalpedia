-- Prove2me | solution 1 for LateralTheory.E.SurjStepPf.phi_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:04:02.515871+00:00
-- url     : https://prove2.me/submissions/80eeac35-d039-4c5e-aa03-62f851ee1f31

import Definitions.hex_9a.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_ZarIndPf
import Definitions.hex_cc.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_SurjStepPf
import Theorems.hex_86.hex_7d.Thm_LateralTheory_E_SurjStepPf_phi_fst
import Theorems.hex_4d.hex_0e.Thm_LateralTheory_E_SurjStepPf_phi_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf
open LateralTheory LateralTheory.E LateralTheory.E.SurjStepPf
set_option linter.unusedSimpArgs false
variable {X S : Scheme.{0}}
namespace LateralTheory.E.SurjStepPf
theorem _root_.solution (p : X ⟶ S) (V W : S.Opens) : phi p V W ≫ psi p V W = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, psi, pullback.lift_fst, phi_fst, Category.id_comp]
  · rw [Category.assoc, psi, pullback.lift_snd, phi_snd, Category.id_comp]
end LateralTheory.E.SurjStepPf
