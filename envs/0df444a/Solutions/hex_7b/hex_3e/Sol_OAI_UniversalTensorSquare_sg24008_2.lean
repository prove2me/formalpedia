-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24008
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:43:00.472482+00:00
-- url     : https://prove2.me/submissions/a9596fee-9fac-4df0-a902-6cfea6b3009a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_61.hex_c9.Thm_OAI_UniversalTensorSquare_sg4622
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_b6.hex_9a.Thm_OAI_UniversalTensorSquare_sg10243

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,5,4,4,3,3,3,2,2,2] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [6,6,4,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4622 _root_.OAI.UniversalTensorSquare.sg10
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10243

end UniversalTensorSquare
end
end OAI
