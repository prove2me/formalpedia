-- Prove2me | solution 1 for V7.main
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:50:06.561132+00:00
-- url     : https://prove2.me/submissions/4ec78dc0-5ccb-48d7-9354-c0958279c8aa

import Definitions.hex_d3.hex_c8.Def_V7_Proofs_Stage8Main_MainExecution
import Definitions.hex_82.hex_bb.Def_V7_MainStatement
import Definitions.hex_23.hex_9a.Def_V7_Proofs_Stage8Main_Main
import Theorems.hex_9b.hex_80.Thm_V7_Stage8Main_main

set_option autoImplicit true
open V7
namespace V7
theorem _root_.solution : V7.MainStatement := Stage8Main.main
end V7
