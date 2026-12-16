-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2633
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:19:50.281508+00:00
-- url     : https://prove2.me/submissions/edd4a3dd-1da3-4777-b5b2-1fc1ce4c1c12

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2e.hex_c7.Thm_OAI_UniversalTensorSquare_sg241
import Theorems.hex_b4.hex_5b.Thm_OAI_UniversalTensorSquare_sg92

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,3,2,1,1,1] [2,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg241 _root_.OAI.UniversalTensorSquare.sg92

end UniversalTensorSquare
end
end OAI
