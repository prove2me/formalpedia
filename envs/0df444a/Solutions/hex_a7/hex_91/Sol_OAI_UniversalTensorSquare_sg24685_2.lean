-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24685
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:36:01.977261+00:00
-- url     : https://prove2.me/submissions/132e3913-2645-486f-ae88-3cee786feea8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_26.hex_ea.Thm_OAI_UniversalTensorSquare_sg5422
import Theorems.hex_e0.hex_40.Thm_OAI_UniversalTensorSquare_sg9250

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,6,4,3,3,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [6,3,3,3,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg5422
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9250

end UniversalTensorSquare
end
end OAI
