-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27155
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:46:56.315676+00:00
-- url     : https://prove2.me/submissions/1d960717-0d6d-4730-b97e-77e128856b57

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_53.hex_0c.Thm_OAI_UniversalTensorSquare_sg68
import Theorems.hex_e0.hex_b3.Thm_OAI_UniversalTensorSquare_sg21125

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,5,3,2,2,2,2,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [5,3,1,1] [3,3,3,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg68
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21125

end UniversalTensorSquare
end
end OAI
