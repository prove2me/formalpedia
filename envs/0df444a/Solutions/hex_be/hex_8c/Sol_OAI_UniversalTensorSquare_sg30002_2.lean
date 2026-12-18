-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30002
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:43:09.201046+00:00
-- url     : https://prove2.me/submissions/c2da6b00-f285-4adb-b759-48cdf55f3a4b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_61.hex_c9.Thm_OAI_UniversalTensorSquare_sg4622
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_00.hex_4c.Thm_OAI_UniversalTensorSquare_sg10366

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,3,3,3,3,3,2,2,2,2,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [6,6,4,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4622 _root_.OAI.UniversalTensorSquare.sg10
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10366

end UniversalTensorSquare
end
end OAI
