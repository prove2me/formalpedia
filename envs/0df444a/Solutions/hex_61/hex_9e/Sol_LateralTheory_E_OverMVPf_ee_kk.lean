-- Prove2me | solution 1 for LateralTheory.E.OverMVPf.ee_kk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:49.373009+00:00
-- url     : https://prove2.me/submissions/3c516891-569f-4546-a207-d23429218a50

import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
import Definitions.hex_fc.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_OverMVPf
import Theorems.hex_ee.hex_e4.Thm_P2M_LateralTheory_E_OverMVPf_kk_fst__814f5818d7f9
import Theorems.hex_b6.hex_f6.Thm_P2M_LateralTheory_E_OverMVPf_kk_snd__5beb9e84beba
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] LateralTheory.E.OverMVPf.kk_fst'

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf LateralTheory.E.InjStepPf
open LateralTheory LateralTheory.E LateralTheory.E.OverMVPf
variable {X S : Scheme.{0}}
namespace LateralTheory.E.OverMVPf
theorem _root_.solution (p : X ⟶ S) (V W : S.Opens) : ee p V W ≫ kk p V W = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, kk_fst', ee, pullback.lift_fst_assoc, resO_fst, Category.id_comp]
  · rw [← cancel_mono (V ⊓ W).ι, Category.assoc, Category.assoc, kk_snd', g0, ee, pullback.lift_fst_assoc,
      resO_fst_assoc, pullback.condition, Category.id_comp]
end LateralTheory.E.OverMVPf
