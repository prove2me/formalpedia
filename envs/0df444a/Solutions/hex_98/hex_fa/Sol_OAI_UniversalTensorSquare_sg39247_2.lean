-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39247
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:56.960847+00:00
-- url     : https://prove2.me/submissions/e9dfd7cf-04a5-42e5-a678-d7ca9d1fcd41

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_30.hex_d6.Thm_OAI_UniversalTensorSquare_sg18913
import Theorems.hex_69.hex_cf.Thm_OAI_UniversalTensorSquare_sg20146

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,6,6,6,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18913 _root_.OAI.UniversalTensorSquare.sg20146

end UniversalTensorSquare
end
end OAI
