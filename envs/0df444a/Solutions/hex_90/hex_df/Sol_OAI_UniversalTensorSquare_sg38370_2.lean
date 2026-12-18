-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38370
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:22.237234+00:00
-- url     : https://prove2.me/submissions/372a4b84-3eb6-4a5d-a30a-dcb53b1af9d9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_62.hex_fc.Thm_OAI_UniversalTensorSquare_sg19618
import Theorems.hex_6f.hex_57.Thm_OAI_UniversalTensorSquare_sg14215

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,8,8,6,2,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [10,8,3,3,2,2,1,1,1,1,1,1,1] [8,3,3,3,3,3,3,3,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15 _root_.OAI.UniversalTensorSquare.sg19618
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14215

end UniversalTensorSquare
end
end OAI
