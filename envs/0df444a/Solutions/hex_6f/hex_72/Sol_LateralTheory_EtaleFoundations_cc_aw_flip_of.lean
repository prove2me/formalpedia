-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.cc_aw_flip_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:02:29.360377+00:00
-- url     : https://prove2.me/submissions/3b547c7b-13db-4dd3-aa35-83994c3c5dac

import Definitions.hex_24.hex_b4.Def_Development_EtaleCohomology_TateTwists_CcCupFlipPf
import Definitions.hex_4d.hex_af.Def_Development_EtaleCohomology_TateTwists_CupflipHomotopyPf
import Definitions.hex_73.hex_88.Def_Development_EtaleCohomology_TateTwists_EtaleFreeModuleCohomologyHomOfComponents
import Definitions.hex_11.hex_cb.Def_Development_EtaleCohomology_TateTwists_EtaleCochainComplexBasicPropertiesOfComponents
import Definitions.hex_99.hex_eb.Def_Development_EtaleCohomology_TateTwists_EtaleEvaluationMapConstructionOfComponents
import Definitions.hex_0c.hex_3b.Def_Development_EtaleCohomology_TateTwists_CcAwFlipPf
import Theorems.hex_94.hex_bc.Thm_LateralTheory_EtaleFoundations_cupflip_ev_ext_pf
import Theorems.hex_e0.hex_a2.Thm_LateralTheory_EtaleFoundations_cupflip_eta_mk_pf
import Theorems.hex_ad.hex_6b.Thm_LateralTheory_EtaleFoundations_cupflip_aw_flip_of
import Theorems.hex_3a.hex_0a.Thm_LateralTheory_EtaleFoundations_cupflip_homotopy_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (hst : LateralTheory.EtaleFoundations.cupflip_steen) (hdl : LateralTheory.EtaleFoundations.cupflip_eta_delta) :
    LateralTheory.EtaleFoundations.cc_aw_flip :=
  LateralTheory.EtaleFoundations.cupflip_aw_flip_of hst (LateralTheory.EtaleFoundations.cupflip_homotopy_of LateralTheory.EtaleFoundations.cupflip_ev_ext_pf
    LateralTheory.EtaleFoundations.cupflip_eta_mk_pf hdl)
end LateralTheory.EtaleFoundations
