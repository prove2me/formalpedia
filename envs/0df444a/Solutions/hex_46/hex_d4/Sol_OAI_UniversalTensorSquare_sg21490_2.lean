-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21490
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:30.350821+00:00
-- url     : https://prove2.me/submissions/71997995-772b-46cf-89ec-1ae351500317

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_7f.Thm_OAI_UniversalTensorSquare_sg235
import Theorems.hex_90.hex_42.Thm_OAI_UniversalTensorSquare_sg6119
import Theorems.hex_72.hex_c2.Thm_OAI_UniversalTensorSquare_sg358

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [10,8,4,3,2,2,2,2,1,1] [10,4,4,3,3,3,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,3,3,2,2,2,2,1,1] [12,4,4,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg235 _root_.OAI.UniversalTensorSquare.sg6119
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg358

end UniversalTensorSquare
end
end OAI
