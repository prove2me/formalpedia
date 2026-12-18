-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40830
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:30:52.486357+00:00
-- url     : https://prove2.me/submissions/ff2edfbe-0a7f-4d5e-8470-421f616cd470

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_9c.hex_9b.Thm_OAI_UniversalTensorSquare_sg20633
import Theorems.hex_6c.hex_e5.Thm_OAI_UniversalTensorSquare_sg13883

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,7,6,5,5,5,2,2,2,2,2,2] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [6,6,3,3,3,3,3,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10 _root_.OAI.UniversalTensorSquare.sg20633
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13883

end UniversalTensorSquare
end
end OAI
