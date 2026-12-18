-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27960
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:45.127847+00:00
-- url     : https://prove2.me/submissions/4e150b3a-df48-4b03-9ffa-f2c6fa1a2dfe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6a.hex_8a.Thm_OAI_UniversalTensorSquare_sg562
import Theorems.hex_3b.hex_62.Thm_OAI_UniversalTensorSquare_sg21248

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,5,3,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg562 _root_.OAI.UniversalTensorSquare.sg21248

end UniversalTensorSquare
end
end OAI
