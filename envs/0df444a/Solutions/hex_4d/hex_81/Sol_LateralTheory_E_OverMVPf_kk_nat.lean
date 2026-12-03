-- Prove2me | solution 1 for LateralTheory.E.OverMVPf.kk_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:02:06.687617+00:00
-- url     : https://prove2.me/submissions/c0ec17af-3e38-4c71-a9d6-ed3227f6cc3b

import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
import Definitions.hex_fc.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_OverMVPf
import Theorems.hex_ee.hex_e4.Thm_P2M_LateralTheory_E_OverMVPf_kk_fst__814f5818d7f9
import Theorems.hex_b6.hex_f6.Thm_P2M_LateralTheory_E_OverMVPf_kk_snd__5beb9e84beba
import Theorems.hex_0e.hex_dc.Thm_LateralTheory_E_OverMVPf_fO_fst
import Theorems.hex_20.hex_2c.Thm_LateralTheory_E_OverMVPf_fO_snd
import Theorems.hex_f0.hex_9d.Thm_LateralTheory_E_InjStepPf_fO_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] LateralTheory.E.OverMVPf.kk_fst'
attribute [reassoc] LateralTheory.E.OverMVPf.fO_fst

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf LateralTheory.E.InjStepPf
open LateralTheory LateralTheory.E LateralTheory.E.OverMVPf
variable {X S : Scheme.{0}}
namespace LateralTheory.E.OverMVPf
theorem _root_.solution {Y : Scheme.{0}} (f : Y ⟶ X) (p : X ⟶ S) (V W : S.Opens) :
    kk (f ≫ p) V W ≫ fO f p (V ⊓ W) = pullback.map _ _ _ _ (fO f p V) (fO f p W) (fO f p (V ⊔ W))
      (fO_res f p le_sup_left) (fO_res f p le_sup_right) ≫ kk p V W := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, fO_fst, kk_fst'_assoc, kk_fst', pullback.lift_fst_assoc, Category.assoc, fO_fst]
  · rw [← cancel_mono (V ⊓ W).ι, Category.assoc, Category.assoc, Category.assoc, Category.assoc, reassoc_of% fO_snd, kk_snd',
      kk_snd', g0, g0, pullback.lift_fst_assoc, Category.assoc, fO_fst_assoc]
end LateralTheory.E.OverMVPf
