-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41786
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:30:39.052181+00:00
-- url     : https://prove2.me/submissions/b359ca6e-7311-4f65-96aa-4eadb57ccf67

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_e7.Thm_OAI_UniversalTensorSquare_sg287
import Theorems.hex_2d.hex_f2.Thm_OAI_UniversalTensorSquare_sg11227
import Theorems.hex_f7.hex_8e.Thm_OAI_UniversalTensorSquare_sg18282

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,8,8,5,5,3,3,2,1,1,1,1,1] := by
  have h12 : RowSquare [8,7,3,2,1,1,1,1,1,1,1,1,1,1,1] [10,7,5,5,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg287 _root_.OAI.UniversalTensorSquare.sg11227
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg18282

end UniversalTensorSquare
end
end OAI
