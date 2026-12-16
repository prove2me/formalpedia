-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3860
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:21:37.464105+00:00
-- url     : https://prove2.me/submissions/198bab96-481b-4340-a8aa-174503a6f27c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_5c.hex_b6.Thm_OAI_UniversalTensorSquare_sg880

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,2,2,2,2,1] [4,2,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg880

end UniversalTensorSquare
end
end OAI
