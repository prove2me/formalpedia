-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26731
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:04.359078+00:00
-- url     : https://prove2.me/submissions/0525e160-73f1-4d64-a72b-556d81e2f192

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_ec.hex_42.Thm_OAI_UniversalTensorSquare_sg5129
import Theorems.hex_32.hex_74.Thm_OAI_UniversalTensorSquare_sg11500

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,6,4,4,1,1,1,1,1] := by
  have h12 : RowSquare [5,4,3,2,1,1,1,1,1,1] [7,2,2,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg5129
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11500

end UniversalTensorSquare
end
end OAI
