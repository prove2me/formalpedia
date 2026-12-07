-- Prove2me | solution 2 for TDLC.evalHomotopyPathI_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:23:11.11657+00:00
-- url     : https://prove2.me/submissions/78deb73f-59cb-4b81-be65-ed9848548791

import Definitions.hex_a2.hex_c5.Def_TDLC_Solution
set_option autoImplicit true
open TDLC
universe u
theorem solution {A B : Type u} (f : A → B) (x : A) :
    evalHomotopyPathI (.nil f) x = Path.nil (f x) := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
