-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41273
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:17.005011+00:00
-- url     : https://prove2.me/submissions/72790f20-f2ed-41cc-a9f3-30a48c56df15

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_c0.hex_c3.Thm_OAI_UniversalTensorSquare_sg14328
import Theorems.hex_47.hex_3d.Thm_OAI_UniversalTensorSquare_sg18912

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,9,7,6,4,4,3,2,1,1,1,1,1] := by
  have h12 : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [10,6,6,4,3,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15 _root_.OAI.UniversalTensorSquare.sg14328
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg18912

end UniversalTensorSquare
end
end OAI
