-- Prove2me | solution 3 for Hadamard668.baseListTable_0_0_3_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:04:00.187648+00:00
-- url     : https://prove2.me/submissions/d43ddff6-a415-4fe9-a86f-3b7124b8593b

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    baseListTable 0 0 3 true = baseExpectedTable 0 0 3 true := by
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
  | (try unfold baseListTable; try unfold true; try unfold baseExpectedTable; first | rfl | ring | abel | norm_num | simp_all | grind)
