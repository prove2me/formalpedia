-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg20248
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:29.920481+00:00
-- url     : https://prove2.me/submissions/1ac20207-1f89-4d68-b1c1-37cb50da7034

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_a2.Thm_OAI_UniversalTensorSquare_sg280
import Theorems.hex_24.hex_27.Thm_OAI_UniversalTensorSquare_sg11203

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [11,6,3,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg280 _root_.OAI.UniversalTensorSquare.sg11203

end UniversalTensorSquare
end
end OAI
