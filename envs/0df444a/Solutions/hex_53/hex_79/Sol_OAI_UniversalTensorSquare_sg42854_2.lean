-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42854
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:30.386258+00:00
-- url     : https://prove2.me/submissions/9fb8e7a1-d778-4f92-8104-4225a5ba9bb5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0e.hex_c6.Thm_OAI_UniversalTensorSquare_sg20512
import Theorems.hex_5d.hex_da.Thm_OAI_UniversalTensorSquare_sg17875

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,8,6,6,5,5,5,5,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20512 _root_.OAI.UniversalTensorSquare.sg17875

end UniversalTensorSquare
end
end OAI
