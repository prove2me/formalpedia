-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32170
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:15.000919+00:00
-- url     : https://prove2.me/submissions/c32adf07-35e8-49f7-9167-9811a923728d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8b.hex_98.Thm_OAI_UniversalTensorSquare_sg20356
import Theorems.hex_f7.hex_8e.Thm_OAI_UniversalTensorSquare_sg18282

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [10,10,9,9,8,3,3,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20356 _root_.OAI.UniversalTensorSquare.sg18282

end UniversalTensorSquare
end
end OAI
