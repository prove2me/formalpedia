-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34172
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:56.497211+00:00
-- url     : https://prove2.me/submissions/8d46105c-6a3e-4ddb-b735-117f79030dcb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_b5.Thm_OAI_UniversalTensorSquare_sg18916
import Theorems.hex_78.hex_a1.Thm_OAI_UniversalTensorSquare_sg19651

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,8,6,4,4,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18916 _root_.OAI.UniversalTensorSquare.sg19651

end UniversalTensorSquare
end
end OAI
