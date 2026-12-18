-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25945
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:43:09.210093+00:00
-- url     : https://prove2.me/submissions/9a9fcc93-1d0c-4fc2-978b-8b683a199722

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_fa.hex_75.Thm_OAI_UniversalTensorSquare_sg6002
import Theorems.hex_a8.hex_6d.Thm_OAI_UniversalTensorSquare_sg10253

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,3,3,3,3,3,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [7,5,5,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg6002
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10253

end UniversalTensorSquare
end
end OAI
