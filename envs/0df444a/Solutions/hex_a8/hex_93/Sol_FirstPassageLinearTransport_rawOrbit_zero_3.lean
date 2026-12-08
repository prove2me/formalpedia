-- Prove2me | solution 3 for FirstPassageLinearTransport.rawOrbit_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:01.451966+00:00
-- url     : https://prove2.me/submissions/808f575c-7269-42ce-a8ae-2fd2713b4472

import Definitions.hex_9e.hex_97.Def_FirstPassageLinearTransport_Basic
import Definitions.hex_15.hex_c5.Def_FirstPassageLinearTransport_RawDynamics
set_option autoImplicit true
open FirstPassageLinearTransport
theorem solution (n : ℕ) : rawOrbit 0 n = n := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold rawOrbit; first | rfl | simp_all | ring | omega | grind | aesop)
