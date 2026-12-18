-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11997
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:47.381853+00:00
-- url     : https://prove2.me/submissions/6d0d7ab3-416b-47bd-917e-23c331830220

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_d3.hex_78.Thm_OAI_UniversalTensorSquare_sg765
import Theorems.hex_9c.hex_bf.Thm_OAI_UniversalTensorSquare_sg2049

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,5,5,2,2,2,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [4,3,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg765
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2049

end UniversalTensorSquare
end
end OAI
