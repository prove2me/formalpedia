-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41005
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:23:06.597567+00:00
-- url     : https://prove2.me/submissions/af353d36-2e50-45f3-9095-68b122f18a27

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316
import Theorems.hex_ee.hex_b6.Thm_OAI_UniversalTensorSquare_sg18747

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,8,7,5,5,4,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20316 _root_.OAI.UniversalTensorSquare.sg18747

end UniversalTensorSquare
end
end OAI
