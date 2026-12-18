-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26850
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:36.861808+00:00
-- url     : https://prove2.me/submissions/3489bbff-f8a7-4c99-95d0-a6b09d0b6a4e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_46.hex_17.Thm_OAI_UniversalTensorSquare_sg6735
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_df.hex_76.Thm_OAI_UniversalTensorSquare_sg7240

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,4,4,3,3,2,2] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1,1,1] [5,5,5,3,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6735 _root_.OAI.UniversalTensorSquare.sg4
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg7240

end UniversalTensorSquare
end
end OAI
