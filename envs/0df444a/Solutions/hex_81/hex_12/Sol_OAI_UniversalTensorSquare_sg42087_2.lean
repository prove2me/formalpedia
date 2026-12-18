-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42087
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:32.126522+00:00
-- url     : https://prove2.me/submissions/3ab13469-d995-4b47-bc40-2d6feedbd422

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_dc.hex_1d.Thm_OAI_UniversalTensorSquare_sg20649
import Theorems.hex_50.hex_d1.Thm_OAI_UniversalTensorSquare_sg16805

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,9,9,9,3,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20649 _root_.OAI.UniversalTensorSquare.sg16805

end UniversalTensorSquare
end
end OAI
