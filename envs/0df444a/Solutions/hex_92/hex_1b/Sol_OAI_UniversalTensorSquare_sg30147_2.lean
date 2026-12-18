-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30147
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:02.860523+00:00
-- url     : https://prove2.me/submissions/a794cd17-a7af-477f-8d9c-5d4cf56e9795

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_d0.hex_af.Thm_OAI_UniversalTensorSquare_sg73
import Theorems.hex_78.hex_4d.Thm_OAI_UniversalTensorSquare_sg21120

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,5,3,2,2,2,2,2,2,2,2,1] := by
  have h12 : RowSquare [5,3,1,1] [5,3,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg73
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21120

end UniversalTensorSquare
end
end OAI
