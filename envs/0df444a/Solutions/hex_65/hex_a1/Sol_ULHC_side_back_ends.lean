-- Prove2me | solution 1 for ULHC.side_back_ends
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:19:41.412043+00:00
-- url     : https://prove2.me/submissions/5975857e-69aa-467c-ae17-495f8aef3c71

import Definitions.hex_b7.hex_d1.Def_ULHC_Enum
import Definitions.hex_df.hex_ae.Def_ULHC_L57
import Definitions.hex_6a.hex_93.Def_ULHC_Created
import Definitions.hex_ff.hex_4b.Def_ULHC_Near
import Theorems.hex_b4.hex_d4.Thm_ULHC_NoTypeIII_at
import Theorems.hex_13.hex_c6.Thm_ULHC_ends_back
import Theorems.hex_58.hex_1c.Thm_ULHC_side_back2


set_option autoImplicit true
open ULHC
open Finset
variable (c : Pt) (s : Side)
namespace ULHC
theorem _root_.solution : Ends (back (nb c (latA s)) s) (back1 (nb c (latA s)) s) (back1 c s) := by
  have := ends_back (nb c (latA s)) s
  rwa [side_back2] at this
end ULHC
