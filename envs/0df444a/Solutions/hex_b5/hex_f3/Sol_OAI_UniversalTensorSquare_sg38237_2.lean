-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38237
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:19.235298+00:00
-- url     : https://prove2.me/submissions/64065410-a8cf-4b6e-8c45-dcf28547588c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_86.hex_77.Thm_OAI_UniversalTensorSquare_sg12925
import Theorems.hex_b5.hex_d0.Thm_OAI_UniversalTensorSquare_sg356
import Theorems.hex_1d.hex_67.Thm_OAI_UniversalTensorSquare_sg14607

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,8,6,4,2,2,2,2,2,2,2] := by
  have h12 : RowSquare [11,9,3,2,1,1,1,1,1,1,1,1,1] [5,5,4,4,3,3,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12925 _root_.OAI.UniversalTensorSquare.sg356
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14607

end UniversalTensorSquare
end
end OAI
