-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40525
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:56.626613+00:00
-- url     : https://prove2.me/submissions/60a4494f-3ab3-480e-8f69-9c6dc9edd4d2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_10.Thm_OAI_UniversalTensorSquare_sg20529
import Theorems.hex_58.hex_c1.Thm_OAI_UniversalTensorSquare_sg17609

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,5,5,5,5,5,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20529 _root_.OAI.UniversalTensorSquare.sg17609

end UniversalTensorSquare
end
end OAI
