-- Prove2me | solution 1 for Csg.rpsCSG_reachOp_lfp_mem_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T00:52:23.44294+00:00
-- url     : https://prove2.me/submissions/1f36d38d-6b2a-4bf0-96e1-a6d93b8d5a87

import Definitions.hex_f0.hex_79.Def_Csg_IntervalCertificate
import Definitions.hex_1f.hex_0d.Def_Csg_RockPaperScissorsLfp
import Definitions.hex_0b.hex_e9.Def_Csg_RockPaperScissorsInterval
import Theorems.hex_e8.hex_02.Thm_Csg_rpsLo_le_of_prefixed
import Theorems.hex_c2.hex_27.Thm_Csg_rpsHi_prefixed
import Theorems.hex_2f.hex_72.Thm_Csg_CSG_reachOp_lfp_mem_Icc_of_certificate


set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution :
    rpsLo ≤ (rpsCSG.reachOp rpsGoalWin2 rpsR_zero).lfp ∧
      (rpsCSG.reachOp rpsGoalWin2 rpsR_zero).lfp ≤ rpsHi :=
  rpsCSG.reachOp_lfp_mem_Icc_of_certificate rpsGoalWin2 rpsR_zero rpsLo rpsHi
    (fun _ hb => rpsLo_le_of_prefixed hb) rpsHi_prefixed
end Csg
