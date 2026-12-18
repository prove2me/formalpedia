-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13764
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:55.766961+00:00
-- url     : https://prove2.me/submissions/ae51015a-9588-4fd1-93e6-7e9a5d997551

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a1.hex_39.Thm_OAI_UniversalTensorSquare_sg1966
import Theorems.hex_a2.hex_2a.Thm_OAI_UniversalTensorSquare_sg3501

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,3,2,2,1,1,1,1,1,1,1,1,1] [7,4,4,3,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1966 _root_.OAI.UniversalTensorSquare.sg3501

end UniversalTensorSquare
end
end OAI
