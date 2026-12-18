-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25163
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:46:28.920529+00:00
-- url     : https://prove2.me/submissions/9caabc7b-26d6-4378-a608-4dd6d15cd90c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_07.hex_d5.Thm_OAI_UniversalTensorSquare_sg6401
import Theorems.hex_96.hex_17.Thm_OAI_UniversalTensorSquare_sg9060

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,4,4,4,2,2,1,1,1] := by
  have h12 : RowSquare [7,6,1,1,1,1,1,1,1,1] [6,3,2,2,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6401
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9060

end UniversalTensorSquare
end
end OAI
