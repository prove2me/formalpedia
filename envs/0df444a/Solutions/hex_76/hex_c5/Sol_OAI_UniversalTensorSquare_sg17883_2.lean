-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg17883
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:04.807992+00:00
-- url     : https://prove2.me/submissions/26133897-0912-43aa-a22a-82f98e24284c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_45.hex_88.Thm_OAI_UniversalTensorSquare_sg13739

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,3,3,2,2,1,1,1,1,1,1,1,1,1] [10,6,5,5,5] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15 _root_.OAI.UniversalTensorSquare.sg13739

end UniversalTensorSquare
end
end OAI
