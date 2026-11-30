-- Prove2me | solution 1 for ULHC.side2_front_ends
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:19:46.160199+00:00
-- url     : https://prove2.me/submissions/02d4acd9-629d-4236-8283-1469909a64f9

import Definitions.hex_b7.hex_d1.Def_ULHC_Enum
import Definitions.hex_df.hex_ae.Def_ULHC_L57
import Definitions.hex_6a.hex_93.Def_ULHC_Created
import Definitions.hex_ff.hex_4b.Def_ULHC_Near
import Theorems.hex_1c.hex_d4.Thm_ULHC_side2_front1
import Theorems.hex_32.hex_9a.Thm_ULHC_side2_front
import Theorems.hex_b4.hex_d4.Thm_ULHC_NoTypeIII_at
import Theorems.hex_f7.hex_40.Thm_ULHC_ends_front


set_option autoImplicit true
open ULHC
open Finset
variable (c : Pt) (s : Side)
namespace ULHC
theorem _root_.solution : Ends (outer2 c s) (front2 c s) (front2 (nb c (latB s)) s) := by
  have := ends_front (nb c (latB s)) s
  rwa [side2_front1, side2_front] at this
end ULHC
