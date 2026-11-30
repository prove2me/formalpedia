-- Prove2me | solution 1 for ULHC.side2_lat1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:43:02.105032+00:00
-- url     : https://prove2.me/submissions/bedac6d2-b36b-4d57-addb-c88ac87b6606

import Definitions.hex_b7.hex_d1.Def_ULHC_Enum
import Definitions.hex_df.hex_ae.Def_ULHC_L57
import Definitions.hex_6a.hex_93.Def_ULHC_Created
import Definitions.hex_ff.hex_4b.Def_ULHC_Near
import Theorems.hex_94.hex_53.Thm_ULHC_lat1_eq
import Theorems.hex_3b.hex_f5.Thm_ULHC_lat2_side_nb


set_option autoImplicit true
open ULHC
open Finset
variable (c : Pt) (s : Side)
namespace ULHC
theorem _root_.solution : lat1 (nb c (latB s)) s = lat2 c s := by
  rw [lat2_side_nb, lat1_eq]
  cases s <;> rfl
end ULHC
