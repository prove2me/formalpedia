-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42810
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:30:51.03746+00:00
-- url     : https://prove2.me/submissions/87a74351-4a11-4d0a-80f8-0caa61b847f3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_59.hex_ff.Thm_OAI_UniversalTensorSquare_sg14762
import Theorems.hex_f7.hex_8e.Thm_OAI_UniversalTensorSquare_sg18282

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,7,7,6,6,6,6,3,2,1,1,1,1,1] := by
  have h12 : RowSquare [8,7,3,2,1,1,1,1,1,1,1,1,1,1,1] [11,4,4,3,3,3,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg14762
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg18282

end UniversalTensorSquare
end
end OAI
