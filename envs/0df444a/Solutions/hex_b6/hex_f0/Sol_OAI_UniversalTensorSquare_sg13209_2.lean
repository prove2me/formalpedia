-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13209
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:54.618909+00:00
-- url     : https://prove2.me/submissions/48a85631-e2c3-4216-950c-241a7e8169f7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_05.Thm_OAI_UniversalTensorSquare_sg1637
import Theorems.hex_d8.hex_c7.Thm_OAI_UniversalTensorSquare_sg2569

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [8,2,2,2,2,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1637 _root_.OAI.UniversalTensorSquare.sg2569

end UniversalTensorSquare
end
end OAI
