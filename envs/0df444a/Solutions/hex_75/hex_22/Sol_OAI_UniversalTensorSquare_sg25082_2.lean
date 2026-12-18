-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25082
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:28:26.334491+00:00
-- url     : https://prove2.me/submissions/f13d6f43-dff7-422f-8879-924990dddc34

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b0.hex_eb.Thm_OAI_UniversalTensorSquare_sg2224
import Theorems.hex_03.hex_84.Thm_OAI_UniversalTensorSquare_sg15521

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2224 _root_.OAI.UniversalTensorSquare.sg15521

end UniversalTensorSquare
end
end OAI
