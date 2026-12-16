-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4091
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:22:22.965247+00:00
-- url     : https://prove2.me/submissions/d6c15834-64d5-46fd-9b92-31433ea0b3fb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bd.hex_9d.Thm_OAI_UniversalTensorSquare_sg71
import Theorems.hex_d3.hex_78.Thm_OAI_UniversalTensorSquare_sg765

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1] [6,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg71 _root_.OAI.UniversalTensorSquare.sg765

end UniversalTensorSquare
end
end OAI
