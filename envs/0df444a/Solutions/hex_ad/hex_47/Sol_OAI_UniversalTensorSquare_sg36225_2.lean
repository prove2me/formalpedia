-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36225
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:13:45.006501+00:00
-- url     : https://prove2.me/submissions/ac14b5fa-78d2-4dd8-9bb8-b9e5eb95f6fc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7d.hex_c9.Thm_OAI_UniversalTensorSquare_sg20538
import Theorems.hex_55.hex_89.Thm_OAI_UniversalTensorSquare_sg17227

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,8,7,5,5,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20538 _root_.OAI.UniversalTensorSquare.sg17227

end UniversalTensorSquare
end
end OAI
