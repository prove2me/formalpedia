-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32647
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:21.738177+00:00
-- url     : https://prove2.me/submissions/3eb1ccd9-acc4-48b6-b8bc-8a74e30040d7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1b.hex_cc.Thm_OAI_UniversalTensorSquare_sg11748
import Theorems.hex_0d.hex_58.Thm_OAI_UniversalTensorSquare_sg841
import Theorems.hex_d6.hex_be.Thm_OAI_UniversalTensorSquare_sg14640

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [10,10,10,10,8,2,2,2,2,2,2,1,1] := by
  have h12 : RowSquare [11,9,2,2,2,1,1,1,1,1,1,1,1] [4,4,4,4,4,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11748 _root_.OAI.UniversalTensorSquare.sg841
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14640

end UniversalTensorSquare
end
end OAI
