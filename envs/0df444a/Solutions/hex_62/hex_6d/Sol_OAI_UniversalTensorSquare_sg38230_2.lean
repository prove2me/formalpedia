-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38230
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:23.681432+00:00
-- url     : https://prove2.me/submissions/369018f0-b824-4482-bb8a-3c8a902e1993

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_58.Thm_OAI_UniversalTensorSquare_sg1202
import Theorems.hex_86.hex_77.Thm_OAI_UniversalTensorSquare_sg12925
import Theorems.hex_b5.hex_9c.Thm_OAI_UniversalTensorSquare_sg12520

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,8,5,5,4,4,2,2,1,1] := by
  have h12 : RowSquare [11,9,3,3,2,2,1,1,1,1,1,1,1] [6,5,4,4,3,3,3,3,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1202 _root_.OAI.UniversalTensorSquare.sg12925
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg12520

end UniversalTensorSquare
end
end OAI
