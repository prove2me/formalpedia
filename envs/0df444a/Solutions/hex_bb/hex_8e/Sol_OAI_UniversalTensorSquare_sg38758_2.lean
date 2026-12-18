-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38758
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:31:53.868908+00:00
-- url     : https://prove2.me/submissions/bf474e02-8aca-404f-a79d-9dbc63653a0c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3a.hex_e4.Thm_OAI_UniversalTensorSquare_sg271
import Theorems.hex_22.hex_f2.Thm_OAI_UniversalTensorSquare_sg18914
import Theorems.hex_ac.hex_8c.Thm_OAI_UniversalTensorSquare_sg11219

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,8,8,4,4,2,1,1,1,1,1] := by
  have h12 : RowSquare [10,8,5,4,3,2,1,1,1,1,1,1,1] [5,5,5,5,3,3,3,3,3,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg271 _root_.OAI.UniversalTensorSquare.sg18914
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11219

end UniversalTensorSquare
end
end OAI
