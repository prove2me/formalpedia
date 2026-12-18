-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24951
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:39:06.74405+00:00
-- url     : https://prove2.me/submissions/a6aa3b77-62a3-4cc7-918b-06263b630b00

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_90.hex_c0.Thm_OAI_UniversalTensorSquare_sg25
import Theorems.hex_9c.hex_4e.Thm_OAI_UniversalTensorSquare_sg5420
import Theorems.hex_de.hex_6c.Thm_OAI_UniversalTensorSquare_sg6943

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,6,3,2,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [8,3,3,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg25 _root_.OAI.UniversalTensorSquare.sg5420
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6943

end UniversalTensorSquare
end
end OAI
