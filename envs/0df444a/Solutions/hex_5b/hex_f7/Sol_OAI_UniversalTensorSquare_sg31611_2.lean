-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31611
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:44:00.876556+00:00
-- url     : https://prove2.me/submissions/2609a421-67e0-45a3-bd3e-513ea84e9636

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_30.hex_15.Thm_OAI_UniversalTensorSquare_sg10105
import Theorems.hex_aa.hex_be.Thm_OAI_UniversalTensorSquare_sg6948

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [11,10,4,4,4,2,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [6,5,1,1,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg10105
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6948

end UniversalTensorSquare
end
end OAI
