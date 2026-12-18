-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg16148
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:10.770924+00:00
-- url     : https://prove2.me/submissions/a893b14d-4a07-444d-90f4-8bb34e4df59e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_04.hex_e0.Thm_OAI_UniversalTensorSquare_sg3620
import Theorems.hex_52.hex_b4.Thm_OAI_UniversalTensorSquare_sg4215

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,4,3,3,2,1,1,1,1,1,1,1,1,1] [6,6,6,4,4,4,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3620 _root_.OAI.UniversalTensorSquare.sg4215

end UniversalTensorSquare
end
end OAI
