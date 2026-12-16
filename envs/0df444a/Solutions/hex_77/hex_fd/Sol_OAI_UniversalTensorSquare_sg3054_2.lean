-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3054
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:22.920398+00:00
-- url     : https://prove2.me/submissions/3186f03e-6a9c-4aa8-b65c-4a9e1327c450

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_80.hex_a8.Thm_OAI_UniversalTensorSquare_sg1521

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,2,1] [6,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg1521

end UniversalTensorSquare
end
end OAI
