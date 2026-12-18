-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25891
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:50:00.907746+00:00
-- url     : https://prove2.me/submissions/ba751a4c-ec0d-464a-b60b-18392c2228d5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_66.Thm_OAI_UniversalTensorSquare_sg23
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_13.hex_81.Thm_OAI_UniversalTensorSquare_sg21317

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,6,6,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [4,2,1,1] [6,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg23 _root_.OAI.UniversalTensorSquare.sg6
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21317

end UniversalTensorSquare
end
end OAI
