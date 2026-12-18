-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10303
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:46.563188+00:00
-- url     : https://prove2.me/submissions/8eb97a4d-4d2d-42ee-85ad-bf8cd6335c53

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_41.hex_42.Thm_OAI_UniversalTensorSquare_sg1336
import Theorems.hex_dc.hex_1e.Thm_OAI_UniversalTensorSquare_sg1339

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,5,4,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1336 _root_.OAI.UniversalTensorSquare.sg1339

end UniversalTensorSquare
end
end OAI
