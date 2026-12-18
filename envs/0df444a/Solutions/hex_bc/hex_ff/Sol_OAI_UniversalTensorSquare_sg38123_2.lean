-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38123
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:47:54.90436+00:00
-- url     : https://prove2.me/submissions/cb796a8e-16d9-4528-9b88-06accc6b5630

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_8b.hex_92.Thm_OAI_UniversalTensorSquare_sg15610
import Theorems.hex_0a.hex_df.Thm_OAI_UniversalTensorSquare_sg19304

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,7,6,6,3,3,2,2,1,1,1] := by
  have h12 : RowSquare [8,6,3,3,2,2,1,1,1,1,1,1,1] [5,4,3,3,3,3,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg15610
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg19304

end UniversalTensorSquare
end
end OAI
