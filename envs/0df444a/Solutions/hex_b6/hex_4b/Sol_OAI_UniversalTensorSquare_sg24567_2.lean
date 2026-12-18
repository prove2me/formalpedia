-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24567
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:40:19.468926+00:00
-- url     : https://prove2.me/submissions/9909ad9b-08e5-4b52-b557-6607e477c309

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_7e.hex_18.Thm_OAI_UniversalTensorSquare_sg7247
import Theorems.hex_b2.hex_20.Thm_OAI_UniversalTensorSquare_sg9730

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,5,5,5,5,2,2,2,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [5,4,4,4,4] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg7247
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9730

end UniversalTensorSquare
end
end OAI
