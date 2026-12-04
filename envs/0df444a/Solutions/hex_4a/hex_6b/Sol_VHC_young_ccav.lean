-- Prove2me | solution 1 for VHC.young_ccav
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:02:41.613643+00:00
-- url     : https://prove2.me/submissions/dec612b2-6a38-4192-a49e-cf955472c97d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a1.hex_04.Thm_VHC_youngControl_bounded_certificates
import Theorems.hex_74.hex_7b.Thm_VHC_YoungControl_add_check_in_P
import Theorems.hex_f0.hex_0d.Thm_VHC_YoungControl_add_graph_reduction
import Theorems.hex_1c.hex_e6.Thm_VHC_vc_member_add
import Theorems.hex_ba.hex_61.Thm_CookPvsNP_polyReducible_trans

open VHC VHC.YoungControl

theorem solution : Sigma2PQ (CCAV true YoungWinner) := by
  constructor
  · exact ⟨Sym, inferInstance, inferInstance, check add, 2, VHC.YoungControl.add_check_in_P,
      youngControl_bounded_certificates.1⟩
  · exact CookPvsNP.polyReducible_trans vc_member_add.2 VHC.YoungControl.add_graph_reduction
