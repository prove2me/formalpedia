-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26151
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:50:24.613058+00:00
-- url     : https://prove2.me/submissions/ae5d5e45-52cd-42b7-99b1-d180ab960eb0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_af.hex_a5.Thm_OAI_UniversalTensorSquare_sg6398
import Theorems.hex_30.hex_d9.Thm_OAI_UniversalTensorSquare_sg8117

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,6,5,5,1,1,1,1] := by
  have h12 : RowSquare [8,6,1,1,1,1,1,1,1,1] [6,3,3,3,3,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg6398
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8117

end UniversalTensorSquare
end
end OAI
