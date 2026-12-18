-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12029
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:50.016486+00:00
-- url     : https://prove2.me/submissions/740eaded-d6ef-4113-ad37-9efb33feaced

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_9f.hex_5c.Thm_OAI_UniversalTensorSquare_sg776
import Theorems.hex_33.hex_ee.Thm_OAI_UniversalTensorSquare_sg2048

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,6,4,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [6,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg776
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2048

end UniversalTensorSquare
end
end OAI
