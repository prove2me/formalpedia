-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23728
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:40:50.567602+00:00
-- url     : https://prove2.me/submissions/c101a410-65dd-4f4f-97d7-50f140a52d9c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bf.hex_35.Thm_OAI_UniversalTensorSquare_sg5261
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32
import Theorems.hex_40.hex_66.Thm_OAI_UniversalTensorSquare_sg6954

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,5,5,5,4,4,3,3,3,2,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [6,5,5,2,2,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5261 _root_.OAI.UniversalTensorSquare.sg32
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6954

end UniversalTensorSquare
end
end OAI
