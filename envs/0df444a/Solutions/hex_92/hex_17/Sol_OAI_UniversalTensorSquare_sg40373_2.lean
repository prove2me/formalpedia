-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40373
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:45.278483+00:00
-- url     : https://prove2.me/submissions/23718bda-b5d6-4806-956f-90c39bdc6acd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d9.hex_22.Thm_OAI_UniversalTensorSquare_sg20521
import Theorems.hex_f9.hex_42.Thm_OAI_UniversalTensorSquare_sg17754

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,6,5,5,5,5,5,5,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20521 _root_.OAI.UniversalTensorSquare.sg17754

end UniversalTensorSquare
end
end OAI
