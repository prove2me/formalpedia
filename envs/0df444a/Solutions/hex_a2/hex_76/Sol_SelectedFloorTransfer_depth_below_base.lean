-- Prove2me | solution 1 for SelectedFloorTransfer.depth_below_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T08:44:21.154279+00:00
-- url     : https://prove2.me/submissions/4b512822-86d8-4e7f-9acb-517561f61f81

import Definitions.hex_37.hex_f4.Def_FloorRecurrence
import Definitions.hex_53.hex_c4.Def_SelectedProfileReal
import Definitions.hex_bf.hex_52.Def_SelectedFloorTransfer
import Theorems.hex_5e.hex_01.Thm_FloorDepth_depth_base


set_option autoImplicit true
open SelectedFloorTransfer
open SelectedProfileCertificate
namespace SelectedFloorTransfer
theorem _root_.solution (e : ℕ) (he : e < m) : depth e = 0 :=
  FloorDepth.depth_base m maxChild maxChild_lt e he
end SelectedFloorTransfer
