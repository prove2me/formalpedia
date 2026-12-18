-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22411
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:12.780868+00:00
-- url     : https://prove2.me/submissions/8a150c16-3b4b-43c3-ac3e-612c9f81229f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fa.hex_1b.Thm_OAI_UniversalTensorSquare_sg6315
import Theorems.hex_05.hex_06.Thm_OAI_UniversalTensorSquare_sg7360

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,9,9,2,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6315 _root_.OAI.UniversalTensorSquare.sg7360

end UniversalTensorSquare
end
end OAI
