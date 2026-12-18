-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40158
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:32:10.475558+00:00
-- url     : https://prove2.me/submissions/142bd490-a80c-4132-adc3-5b96dd6f1277

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_f4.Thm_OAI_UniversalTensorSquare_sg275
import Theorems.hex_1f.hex_92.Thm_OAI_UniversalTensorSquare_sg18911
import Theorems.hex_df.hex_28.Thm_OAI_UniversalTensorSquare_sg11212

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,12,7,7,6,4,4,3,2,2,1,1,1] := by
  have h12 : RowSquare [10,8,5,4,3,2,1,1,1,1,1,1,1] [6,6,4,4,3,3,3,2,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg275 _root_.OAI.UniversalTensorSquare.sg18911
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11212

end UniversalTensorSquare
end
end OAI
