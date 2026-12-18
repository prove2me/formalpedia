-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36128
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:16.994221+00:00
-- url     : https://prove2.me/submissions/59ca3212-dda5-4889-9566-5b9eda272dfe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d8.hex_16.Thm_OAI_UniversalTensorSquare_sg42
import Theorems.hex_07.hex_99.Thm_OAI_UniversalTensorSquare_sg15611
import Theorems.hex_ea.hex_08.Thm_OAI_UniversalTensorSquare_sg14235

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,8,5,5,5,2,2,2,2,2,1] := by
  have h12 : RowSquare [10,8,3,3,2,2,1,1,1,1,1,1,1] [7,6,3,3,3,3,3,3,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg42 _root_.OAI.UniversalTensorSquare.sg15611
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14235

end UniversalTensorSquare
end
end OAI
