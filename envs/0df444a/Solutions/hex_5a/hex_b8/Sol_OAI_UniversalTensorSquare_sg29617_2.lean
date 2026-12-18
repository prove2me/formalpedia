-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29617
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:43.569348+00:00
-- url     : https://prove2.me/submissions/66b42489-cfec-47bd-a95d-ce428bfc4167

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_54.Thm_OAI_UniversalTensorSquare_sg8434
import Theorems.hex_a7.hex_34.Thm_OAI_UniversalTensorSquare_sg10299

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,4,4,3,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8434 _root_.OAI.UniversalTensorSquare.sg10299

end UniversalTensorSquare
end
end OAI
