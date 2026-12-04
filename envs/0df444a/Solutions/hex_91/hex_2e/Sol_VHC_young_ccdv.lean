-- Prove2me | solution 1 for VHC.young_ccdv
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:02:41.669122+00:00
-- url     : https://prove2.me/submissions/b1b93326-46aa-4863-b1a3-09e7b7abf63e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a1.hex_04.Thm_VHC_youngControl_bounded_certificates
import Theorems.hex_49.hex_f2.Thm_VHC_YoungControl_del_check_in_P
import Theorems.hex_10.hex_45.Thm_VHC_YoungControl_del_graph_reduction
import Theorems.hex_05.hex_6e.Thm_VHC_is_member_delete
import Theorems.hex_ba.hex_61.Thm_CookPvsNP_polyReducible_trans

open VHC VHC.YoungControl

theorem solution : Sigma2PQ (CCDV YoungWinner) := by
  constructor
  · exact ⟨Sym, inferInstance, inferInstance, check del, 2, VHC.YoungControl.del_check_in_P,
      youngControl_bounded_certificates.2⟩
  · exact CookPvsNP.polyReducible_trans is_member_delete.2 VHC.YoungControl.del_graph_reduction
