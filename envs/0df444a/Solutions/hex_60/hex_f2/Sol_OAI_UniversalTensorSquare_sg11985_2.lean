-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11985
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:44.202493+00:00
-- url     : https://prove2.me/submissions/dd3f204c-82ee-4f89-9f40-0099d13d2533

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_c1.hex_65.Thm_OAI_UniversalTensorSquare_sg768
import Theorems.hex_f7.hex_cd.Thm_OAI_UniversalTensorSquare_sg2046

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,5,4,3,3,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [4,3,3,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg768
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2046

end UniversalTensorSquare
end
end OAI
