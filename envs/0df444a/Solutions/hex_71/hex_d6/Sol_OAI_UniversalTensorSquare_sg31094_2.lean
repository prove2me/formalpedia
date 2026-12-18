-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31094
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:43:28.258787+00:00
-- url     : https://prove2.me/submissions/3c9214e9-e408-4597-8b59-5b0ef7db4271

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_e9.hex_b0.Thm_OAI_UniversalTensorSquare_sg6891
import Theorems.hex_b6.hex_9a.Thm_OAI_UniversalTensorSquare_sg10243

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,6,6,3,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [5,4,2,2,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg6891
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10243

end UniversalTensorSquare
end
end OAI
