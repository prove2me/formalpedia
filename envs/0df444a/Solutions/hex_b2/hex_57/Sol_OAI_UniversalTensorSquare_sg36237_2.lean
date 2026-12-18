-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36237
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:20.767097+00:00
-- url     : https://prove2.me/submissions/2e2a164c-c3c1-43fb-9520-351c364e893f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_10.hex_81.Thm_OAI_UniversalTensorSquare_sg15128
import Theorems.hex_07.hex_99.Thm_OAI_UniversalTensorSquare_sg15611

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,8,7,6,3,3,2,2,2,1] := by
  have h12 : RowSquare [8,7,3,2,2,1,1,1,1,1,1,1,1,1,1] [8,7,5,3,3,3,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg15128
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg15611

end UniversalTensorSquare
end
end OAI
