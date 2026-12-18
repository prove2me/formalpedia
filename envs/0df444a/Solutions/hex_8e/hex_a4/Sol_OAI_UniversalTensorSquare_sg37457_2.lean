-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37457
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:15:29.93499+00:00
-- url     : https://prove2.me/submissions/231ca8e6-b9ed-47dc-a1eb-5dc1fefa9bef

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_18.hex_47.Thm_OAI_UniversalTensorSquare_sg20518
import Theorems.hex_1f.hex_05.Thm_OAI_UniversalTensorSquare_sg17391

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,9,8,7,6,4,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20518 _root_.OAI.UniversalTensorSquare.sg17391

end UniversalTensorSquare
end
end OAI
