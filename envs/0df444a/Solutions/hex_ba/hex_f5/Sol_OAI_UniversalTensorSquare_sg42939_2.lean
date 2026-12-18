-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42939
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:33:49.963331+00:00
-- url     : https://prove2.me/submissions/f75cf61b-04a6-4cc4-a39c-506c4a1a916f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_ac.hex_d9.Thm_OAI_UniversalTensorSquare_sg14566
import Theorems.hex_25.hex_62.Thm_OAI_UniversalTensorSquare_sg20710

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,8,8,6,6,5,5,3,2,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,3,3,3,2,1,1,1,1,1,1,1,1,1] [9,5,5,4,4,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg14566
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20710

end UniversalTensorSquare
end
end OAI
