-- Prove2me | solution 1 for LateralTheory.E.OverMVPf.kk_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:59:31.05533+00:00
-- url     : https://prove2.me/submissions/c16d185b-78d3-4dd6-b9ca-2a54474c40d8

import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
import Definitions.hex_fc.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_OverMVPf
import Theorems.hex_de.hex_55.Thm_LateralTheory_E_OverMVPf_resO_snd
import Theorems.hex_ee.hex_e4.Thm_P2M_LateralTheory_E_OverMVPf_kk_fst__814f5818d7f9
import Theorems.hex_b6.hex_f6.Thm_P2M_LateralTheory_E_OverMVPf_kk_snd__5beb9e84beba
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] LateralTheory.E.OverMVPf.resO_snd
attribute [reassoc] LateralTheory.E.OverMVPf.kk_fst'

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf LateralTheory.E.InjStepPf
open LateralTheory LateralTheory.E LateralTheory.E.OverMVPf
variable {X S : Scheme.{0}}
namespace LateralTheory.E.OverMVPf
theorem _root_.solution (p : X ⟶ S) (V W : S.Opens) : kk p V W ≫ resO p (inf_le_left : V ⊓ W ≤ V) = pullback.fst _ _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, resO_fst, kk_fst']
  · rw [← cancel_mono V.ι, Category.assoc, Category.assoc, resO_snd, kk_snd', overOpenPullbackStructureMap_eq_via_left_open, Category.assoc]
end LateralTheory.E.OverMVPf
