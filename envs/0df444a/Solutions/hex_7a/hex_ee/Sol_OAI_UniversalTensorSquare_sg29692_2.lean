-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29692
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:45:55.308769+00:00
-- url     : https://prove2.me/submissions/79f80ced-ab0b-46d9-8a1a-da6d54774909

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_fd.hex_90.Thm_OAI_UniversalTensorSquare_sg7780
import Theorems.hex_a2.hex_66.Thm_OAI_UniversalTensorSquare_sg9255

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,5,5,3,2,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [4,3,2,2,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg7780
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9255

end UniversalTensorSquare
end
end OAI
