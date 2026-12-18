-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33975
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:18.771991+00:00
-- url     : https://prove2.me/submissions/5b8686f7-036e-4811-acff-e2f4032ac709

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8b.hex_98.Thm_OAI_UniversalTensorSquare_sg20356
import Theorems.hex_09.hex_75.Thm_OAI_UniversalTensorSquare_sg18286

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,8,3,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20356 _root_.OAI.UniversalTensorSquare.sg18286

end UniversalTensorSquare
end
end OAI
