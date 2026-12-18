-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg43141
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:32:27.786563+00:00
-- url     : https://prove2.me/submissions/272a3a9b-c944-4cb3-94ea-e38559c46578

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_a2.Thm_OAI_UniversalTensorSquare_sg280
import Theorems.hex_47.hex_3d.Thm_OAI_UniversalTensorSquare_sg18912
import Theorems.hex_8f.hex_58.Thm_OAI_UniversalTensorSquare_sg11208

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,9,8,8,7,3,3,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [10,8,5,4,3,2,1,1,1,1,1,1,1] [7,6,4,3,3,3,3,3,2,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg280 _root_.OAI.UniversalTensorSquare.sg18912
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11208

end UniversalTensorSquare
end
end OAI
