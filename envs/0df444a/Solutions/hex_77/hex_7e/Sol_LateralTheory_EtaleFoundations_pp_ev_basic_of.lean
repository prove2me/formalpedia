-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.pp_ev_basic_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:48:18.180439+00:00
-- url     : https://prove2.me/submissions/e026b554-e4fa-4d1f-8e51-9dca503426c1

import Definitions.hex_84.hex_95.Def_Development_EtaleCohomology_TateTwists_EtaleSemilinearCohomologyOperationExistsOfEvalua
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_ba.hex_51.Def_Development_EtaleCohomology_TateTwists_PpEvBasicPf
import Theorems.hex_3e.hex_a1.Thm_LateralTheory_EtaleFoundations_EvBasicPf_ev_sub
import Theorems.hex_de.hex_31.Thm_LateralTheory_EtaleFoundations_EvBasicPf_ev_zero
import Theorems.hex_03.hex_bd.Thm_LateralTheory_EtaleFoundations_EvBasicPf_ev_zsmul
import Theorems.hex_c7.hex_b7.Thm_LateralTheory_EtaleFoundations_EvBasicPf_ev_post
import Theorems.hex_30.hex_93.Thm_LateralTheory_EtaleFoundations_EvBasicPf_ev_pre
import Theorems.hex_bc.hex_5f.Thm_LateralTheory_KummerTheory_AW_ev_add
import Theorems.hex_15.hex_6f.Thm_LateralTheory_KummerTheory_AW_ev_ext
import Theorems.hex_41.hex_02.Thm_LateralTheory_KummerTheory_AW_ev_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.EtaleFoundations.EvBasicPf LateralTheory.KummerTheory.AW
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : LateralTheory.EtaleFoundations.pp_ev_basic := fun _ _ =>
  ⟨fun α β p s h U x => ⟨ev_add α β p s h U x, ev_sub α β p s h U x, ev_zero p s h U x, fun c => ev_zsmul c α p s h U x⟩,
   fun α p s h _ _ g x => ev_res α p s h g x,
   fun α β hh => ev_ext α β hh,
   fun f α p s h U x => ev_pre f α p s h U x,
   fun m α p s h U x => ev_post m α p s h U x⟩
end LateralTheory.EtaleFoundations
