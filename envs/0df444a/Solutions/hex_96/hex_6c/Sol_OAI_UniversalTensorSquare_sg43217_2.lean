-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg43217
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:32:27.868532+00:00
-- url     : https://prove2.me/submissions/f016171d-ada3-45c4-8a18-f1e05ad81903

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_f4.Thm_OAI_UniversalTensorSquare_sg275
import Theorems.hex_19.hex_ef.Thm_OAI_UniversalTensorSquare_sg18910
import Theorems.hex_9a.hex_4f.Thm_OAI_UniversalTensorSquare_sg11226

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,10,7,7,6,4,3,2,2,2,2,1,1,1] := by
  have h12 : RowSquare [10,8,5,4,3,2,1,1,1,1,1,1,1] [6,6,4,4,3,3,3,2,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg275 _root_.OAI.UniversalTensorSquare.sg18910
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11226

end UniversalTensorSquare
end
end OAI
