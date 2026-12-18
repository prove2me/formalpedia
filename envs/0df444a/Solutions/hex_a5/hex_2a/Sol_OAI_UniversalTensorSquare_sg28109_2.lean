-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28109
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:00.693148+00:00
-- url     : https://prove2.me/submissions/54833a70-14c1-43d8-8118-8db8c20494c9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_6a.hex_8a.Thm_OAI_UniversalTensorSquare_sg562
import Theorems.hex_34.hex_b9.Thm_OAI_UniversalTensorSquare_sg21131

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,5,4,4,4,4,2,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,3,1,1] [3,2,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg562
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21131

end UniversalTensorSquare
end
end OAI
