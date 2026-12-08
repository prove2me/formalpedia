-- Prove2me | solution 3 for BitcoinMuSig.tp_G
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:08.409567+00:00
-- url     : https://prove2.me/submissions/ca7ecec7-370d-4104-865f-6e0fe019d201

import Definitions.hex_b3.hex_87.Def_BitcoinMuSig
open BitcoinMuSig BitcoinSig BitcoinTaproot
theorem solution : tp G = Gpt := by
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
  | (try unfold Gpt; first | rfl | ring | abel | norm_num | simp_all | grind)
