-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33895
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:53.435606+00:00
-- url     : https://prove2.me/submissions/df4d5401-4119-447a-9e16-c144c0d34c83

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_31.Thm_OAI_UniversalTensorSquare_sg19624
import Theorems.hex_16.hex_8b.Thm_OAI_UniversalTensorSquare_sg18926

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,6,4,4,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19624 _root_.OAI.UniversalTensorSquare.sg18926

end UniversalTensorSquare
end
end OAI
