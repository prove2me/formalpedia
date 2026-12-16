-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1765
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:56.289869+00:00
-- url     : https://prove2.me/submissions/3c91853c-e784-4439-95a4-53c6b6af56ec

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_35.hex_c4.Thm_OAI_UniversalTensorSquare_sg903

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,2,1,1,1,1] [3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg903

end UniversalTensorSquare
end
end OAI
