-- Prove2me | solution 3 for Hadamard668.topTopList_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:55.980279+00:00
-- url     : https://prove2.me/submissions/8567515f-d143-44f0-882d-180b288b37eb

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution : topTopCheckList = true := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold topTopCheckList; try unfold true; first | rfl | ring | abel | norm_num | simp_all | grind)
