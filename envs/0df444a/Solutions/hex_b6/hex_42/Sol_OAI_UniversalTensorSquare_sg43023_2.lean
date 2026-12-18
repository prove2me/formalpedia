-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg43023
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:55.148353+00:00
-- url     : https://prove2.me/submissions/fafac456-bdc7-4a68-ac2d-a9472063524a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a5.hex_f9.Thm_OAI_UniversalTensorSquare_sg20523
import Theorems.hex_30.hex_77.Thm_OAI_UniversalTensorSquare_sg17871

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,9,6,6,5,5,4,4,4,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20523 _root_.OAI.UniversalTensorSquare.sg17871

end UniversalTensorSquare
end
end OAI
