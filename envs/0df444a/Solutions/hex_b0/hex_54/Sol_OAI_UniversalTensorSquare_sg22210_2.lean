-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22210
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:46.597834+00:00
-- url     : https://prove2.me/submissions/6096b85a-0b11-4a4e-a0f5-b295f9bbda8e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fa.hex_1b.Thm_OAI_UniversalTensorSquare_sg6315
import Theorems.hex_29.hex_3f.Thm_OAI_UniversalTensorSquare_sg7318

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,7,7,4,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6315 _root_.OAI.UniversalTensorSquare.sg7318

end UniversalTensorSquare
end
end OAI
