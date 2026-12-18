-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7526
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:41:38.346472+00:00
-- url     : https://prove2.me/submissions/c884618c-9e09-476d-8080-89cce0d9dddb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_85.hex_fe.Thm_OAI_UniversalTensorSquare_sg595
import Theorems.hex_ee.hex_d8.Thm_OAI_UniversalTensorSquare_sg1327

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [4,4,2,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg595 _root_.OAI.UniversalTensorSquare.sg1327

end UniversalTensorSquare
end
end OAI
