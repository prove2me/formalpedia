-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21796
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:57:08.703715+00:00
-- url     : https://prove2.me/submissions/9151cd5e-1a70-49b7-b1c0-7db6f1547679

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_eb.hex_a0.Thm_OAI_UniversalTensorSquare_sg6162
import Theorems.hex_78.hex_1b.Thm_OAI_UniversalTensorSquare_sg7528

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,5,5,5,5,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6162 _root_.OAI.UniversalTensorSquare.sg7528

end UniversalTensorSquare
end
end OAI
