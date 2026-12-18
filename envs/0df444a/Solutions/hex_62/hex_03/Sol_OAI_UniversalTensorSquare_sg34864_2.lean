-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34864
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:10:46.152362+00:00
-- url     : https://prove2.me/submissions/8dc6597a-f628-4ae9-a2c6-496deb65ca83

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_13.hex_57.Thm_OAI_UniversalTensorSquare_sg20509
import Theorems.hex_5f.hex_91.Thm_OAI_UniversalTensorSquare_sg17335

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,7,6,4,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20509 _root_.OAI.UniversalTensorSquare.sg17335

end UniversalTensorSquare
end
end OAI
