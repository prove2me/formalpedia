-- Prove2me | solution 1 for PalomarZF207.internal_tm_decode_sound
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-11-27T16:49:48.886283+00:00
-- url     : https://prove2.me/submissions/9b098a08-3c4e-40b9-bc7a-4c2e8fabc846

import Definitions.hex_ad.hex_83.Def_palomar_zf207_history
import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_13.hex_74.Def_palomar_zf207_internal_prov
import Definitions.hex_dc.hex_c3.Def_palomar_zf207_internal_tm
import Definitions.hex_a9.hex_d6.Def_palomar_zf207_tm_check
import Definitions.hex_f1.hex_cc.Def_palomar_zf207_internal_rm
import Definitions.hex_12.hex_92.Def_palomar_zf207_tm_gadgets
import Theorems.hex_88.hex_43.Thm_PalomarZF207_internal_tm_scan_loops
import Theorems.hex_c7.hex_72.Thm_PalomarZF207_internal_tm_decode_from_scans

open PalomarZF207

theorem solution :
    ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      PalomarZF207InternalRM.InternalRegMachine E :=
  fun V E hNE hM =>
    PalomarZF207.internal_tm_decode_from_scans V E hNE hM
      (PalomarZF207.internal_tm_scan_loops V E hNE hM)
