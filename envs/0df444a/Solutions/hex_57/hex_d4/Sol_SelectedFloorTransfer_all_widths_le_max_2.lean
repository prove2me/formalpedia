-- Prove2me | solution 2 for SelectedFloorTransfer.all_widths_le_max
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:06.877863+00:00
-- url     : https://prove2.me/submissions/a4b241f5-0871-4dc0-a70f-04305ea7a226

import Definitions.hex_37.hex_f4.Def_FloorRecurrence
import Definitions.hex_53.hex_c4.Def_SelectedProfileReal
import Definitions.hex_bf.hex_52.Def_SelectedFloorTransfer
set_option autoImplicit true
open SelectedFloorTransfer
open SelectedProfileCertificate
theorem solution : rows.all (fun r => decide (r.width ≤ maxChild)) = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
