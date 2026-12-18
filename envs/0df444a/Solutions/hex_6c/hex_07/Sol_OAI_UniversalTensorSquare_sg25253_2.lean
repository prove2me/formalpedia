-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25253
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:15.521211+00:00
-- url     : https://prove2.me/submissions/65c38127-f3f5-4f9a-b60d-7fa371a7fcbe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_7f.hex_87.Thm_OAI_UniversalTensorSquare_sg11439
import Theorems.hex_bf.hex_35.Thm_OAI_UniversalTensorSquare_sg5261

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,6,3,3,3,1,1,1,1] := by
  have h12 : RowSquare [8,6,2,1,1,1,1,1,1,1,1,1] [6,3,3,3,3,3,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg11439
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5261

end UniversalTensorSquare
end
end OAI
