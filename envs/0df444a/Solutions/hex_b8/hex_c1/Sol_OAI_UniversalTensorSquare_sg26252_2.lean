-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26252
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:46:52.272262+00:00
-- url     : https://prove2.me/submissions/3db518f8-85a2-462f-8510-db0de6e73f29

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_41.hex_01.Thm_OAI_UniversalTensorSquare_sg6394
import Theorems.hex_06.hex_2a.Thm_OAI_UniversalTensorSquare_sg9140

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,5,4,4,4,4,2,1,1,1] := by
  have h12 : RowSquare [7,6,1,1,1,1,1,1,1,1] [5,3,2,2,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6394
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9140

end UniversalTensorSquare
end
end OAI
