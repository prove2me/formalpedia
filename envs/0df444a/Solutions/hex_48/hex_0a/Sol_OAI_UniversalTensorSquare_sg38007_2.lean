-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38007
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:36.137145+00:00
-- url     : https://prove2.me/submissions/85ca8c26-5895-4600-be43-ee4b40bd6c6e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_86.hex_77.Thm_OAI_UniversalTensorSquare_sg12925
import Theorems.hex_0e.hex_00.Thm_OAI_UniversalTensorSquare_sg460
import Theorems.hex_ea.hex_08.Thm_OAI_UniversalTensorSquare_sg14235

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,6,5,5,5,4,2,2,1,1,1] := by
  have h12 : RowSquare [10,8,3,3,2,2,1,1,1,1,1,1,1] [7,4,4,4,3,3,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12925 _root_.OAI.UniversalTensorSquare.sg460
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14235

end UniversalTensorSquare
end
end OAI
