-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg43093
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:57.511499+00:00
-- url     : https://prove2.me/submissions/71a2638b-bf37-494c-be42-975641e24695

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d8.hex_16.Thm_OAI_UniversalTensorSquare_sg42
import Theorems.hex_1f.hex_bb.Thm_OAI_UniversalTensorSquare_sg15644
import Theorems.hex_d2.hex_f0.Thm_OAI_UniversalTensorSquare_sg13772

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,9,8,6,5,5,5,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [7,6,3,3,3,3,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg42 _root_.OAI.UniversalTensorSquare.sg15644
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13772

end UniversalTensorSquare
end
end OAI
