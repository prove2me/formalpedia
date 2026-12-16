-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2704
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:01.686765+00:00
-- url     : https://prove2.me/submissions/25ebe0d1-9678-43c3-926a-ceb0747bea10

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_32.hex_8c.Thm_OAI_UniversalTensorSquare_sg105
import Theorems.hex_9f.hex_a9.Thm_OAI_UniversalTensorSquare_sg238

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg105 _root_.OAI.UniversalTensorSquare.sg238

end UniversalTensorSquare
end
end OAI
