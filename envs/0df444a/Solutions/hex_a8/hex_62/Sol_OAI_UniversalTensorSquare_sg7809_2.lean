-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7809
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:38.323318+00:00
-- url     : https://prove2.me/submissions/7ca96e76-48a2-4322-9d0d-89235d300812

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ee.hex_42.Thm_OAI_UniversalTensorSquare_sg892
import Theorems.hex_59.hex_d2.Thm_OAI_UniversalTensorSquare_sg895

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1] [5,4,4,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg892 _root_.OAI.UniversalTensorSquare.sg895

end UniversalTensorSquare
end
end OAI
