-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35473
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:41.939486+00:00
-- url     : https://prove2.me/submissions/b980ef13-7bfb-498a-9458-26cec0f512e1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_f4.hex_f4.Thm_OAI_UniversalTensorSquare_sg20533
import Theorems.hex_02.hex_34.Thm_OAI_UniversalTensorSquare_sg13840

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,6,6,6,6,6,5,5,4,2,2,1,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [6,5,5,5,4,4,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg20533
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13840

end UniversalTensorSquare
end
end OAI
