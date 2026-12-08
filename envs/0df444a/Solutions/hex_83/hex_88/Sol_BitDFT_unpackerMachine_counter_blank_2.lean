-- Prove2me | solution 2 for BitDFT.unpackerMachine_counter_blank
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:36:31.381486+00:00
-- url     : https://prove2.me/submissions/6c82d3fd-668c-440f-a2fa-1e5de68a52e7

import Definitions.hex_bd.hex_cb.Def_BitDFT_unpackerMachineV2
theorem solution (t y : List Bool) :
    (BitDFT.Unpacker.machine.step^[3] (BitDFT.Unpacker.machine.initCfg (true :: t) y)).cells
      (⟨5, by delta BitDFT.Unpacker.machine; norm_num⟩ : Fin BitDFT.Unpacker.machine.k) 1
      = BitDFT.Unpacker.machine.blank := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
