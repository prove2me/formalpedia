-- Prove2me | solution 1 for LateralTheory.E.SurjStepPf.phi_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:58:58.780734+00:00
-- url     : https://prove2.me/submissions/8fec1e9b-4fbc-4a4e-a50f-6455e6759357

import Definitions.hex_9a.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_ZarIndPf
import Definitions.hex_cc.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_SurjStepPf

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
theorem _root_.solution (p : X ⟶ S) (V W : S.Opens) : phi p V W ≫ resO p inf_le_right = pullback.snd _ _ := by
  rw [← cancel_mono (resO p (le_sup_right : W ≤ V ⊔ W)), Category.assoc, resO_comp, ← pullback.condition]
  exact phi_fac p V W
end LateralTheory.E.SurjStepPf
