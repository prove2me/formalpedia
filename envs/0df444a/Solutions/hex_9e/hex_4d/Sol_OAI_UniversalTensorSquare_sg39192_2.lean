-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39192
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:47.585625+00:00
-- url     : https://prove2.me/submissions/2843f7e1-7e51-49f3-a406-4f7e29335c2d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_5c.Thm_OAI_UniversalTensorSquare_sg20511
import Theorems.hex_d4.hex_d5.Thm_OAI_UniversalTensorSquare_sg17744

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,5,5,5,5,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20511 _root_.OAI.UniversalTensorSquare.sg17744

end UniversalTensorSquare
end
end OAI
