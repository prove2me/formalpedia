-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39696
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:29:48.064873+00:00
-- url     : https://prove2.me/submissions/d8ea9a49-d042-49c7-936b-7f001a7e537c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_38.hex_1b.Thm_OAI_UniversalTensorSquare_sg20505
import Theorems.hex_3e.hex_54.Thm_OAI_UniversalTensorSquare_sg13848

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,7,6,5,2,2,2,2,2,2] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [5,5,4,4,3,2,2,2,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg20505
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13848

end UniversalTensorSquare
end
end OAI
