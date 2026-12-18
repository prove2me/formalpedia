-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38282
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:21.359723+00:00
-- url     : https://prove2.me/submissions/dda06ef6-1aa2-446a-bb02-a0106a4088c3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_86.hex_77.Thm_OAI_UniversalTensorSquare_sg12925
import Theorems.hex_0e.hex_00.Thm_OAI_UniversalTensorSquare_sg460
import Theorems.hex_6f.hex_57.Thm_OAI_UniversalTensorSquare_sg14215

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,8,6,6,4,2,2,1,1,1,1] := by
  have h12 : RowSquare [10,8,3,3,2,2,1,1,1,1,1,1,1] [7,4,4,4,3,3,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12925 _root_.OAI.UniversalTensorSquare.sg460
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14215

end UniversalTensorSquare
end
end OAI
