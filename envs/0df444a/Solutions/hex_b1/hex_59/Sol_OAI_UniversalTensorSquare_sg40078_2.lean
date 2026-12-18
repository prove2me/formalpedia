-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40078
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:32:10.271157+00:00
-- url     : https://prove2.me/submissions/2b18c808-e3b4-40ae-ad18-d85aeb846486

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_f4.Thm_OAI_UniversalTensorSquare_sg275
import Theorems.hex_1f.hex_92.Thm_OAI_UniversalTensorSquare_sg18911
import Theorems.hex_ba.hex_2a.Thm_OAI_UniversalTensorSquare_sg11215

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,12,7,6,5,5,4,4,2,2,1,1,1] := by
  have h12 : RowSquare [10,8,5,4,3,2,1,1,1,1,1,1,1] [6,6,4,4,3,3,3,2,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg275 _root_.OAI.UniversalTensorSquare.sg18911
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11215

end UniversalTensorSquare
end
end OAI
