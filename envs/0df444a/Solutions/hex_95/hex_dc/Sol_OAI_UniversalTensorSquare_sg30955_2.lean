-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30955
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:43:28.180358+00:00
-- url     : https://prove2.me/submissions/de56cd20-afc0-47a0-92c4-10f43815a0fe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_e9.hex_b0.Thm_OAI_UniversalTensorSquare_sg6891
import Theorems.hex_3f.hex_b9.Thm_OAI_UniversalTensorSquare_sg10236

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,5,5,3,2,2,2,2,1,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [5,4,2,2,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg6891
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10236

end UniversalTensorSquare
end
end OAI
