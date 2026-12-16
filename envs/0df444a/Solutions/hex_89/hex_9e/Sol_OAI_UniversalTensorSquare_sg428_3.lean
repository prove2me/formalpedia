-- Prove2me | solution 3 for OAI.UniversalTensorSquare.sg428
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:15.818972+00:00
-- url     : https://prove2.me/submissions/c62c5e08-5efb-4371-92c2-851c27197bc5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_41.hex_ea.Thm_OAI_UniversalTensorSquare_sg108
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2,1,1,1,1,1,1,1] [7,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg108 _root_.OAI.UniversalTensorSquare.sg4

end UniversalTensorSquare
end
end OAI
