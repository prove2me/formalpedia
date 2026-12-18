-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29661
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:43:10.281163+00:00
-- url     : https://prove2.me/submissions/9f79f630-8908-4a97-9250-68e2da311051

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_fa.hex_75.Thm_OAI_UniversalTensorSquare_sg6002
import Theorems.hex_4e.hex_5e.Thm_OAI_UniversalTensorSquare_sg10182

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,5,3,3,3,3,1,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [7,5,5,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg6002
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10182

end UniversalTensorSquare
end
end OAI
