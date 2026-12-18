-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39204
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:32:09.23421+00:00
-- url     : https://prove2.me/submissions/ff73c217-9d0c-4627-b91f-c0dfcb3fc4f7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3a.hex_e4.Thm_OAI_UniversalTensorSquare_sg271
import Theorems.hex_30.hex_d6.Thm_OAI_UniversalTensorSquare_sg18913
import Theorems.hex_e7.hex_37.Thm_OAI_UniversalTensorSquare_sg11231

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,6,5,4,4,4,3,2,1,1,1] := by
  have h12 : RowSquare [10,8,5,4,3,2,1,1,1,1,1,1,1] [5,5,5,5,3,3,3,3,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg271 _root_.OAI.UniversalTensorSquare.sg18913
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11231

end UniversalTensorSquare
end
end OAI
