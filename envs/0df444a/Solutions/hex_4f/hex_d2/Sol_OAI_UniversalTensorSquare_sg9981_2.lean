-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9981
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:40.136422+00:00
-- url     : https://prove2.me/submissions/02bb44bd-2300-4d05-b8ff-e47eb5d63757

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b4.hex_da.Thm_OAI_UniversalTensorSquare_sg1388
import Theorems.hex_66.hex_51.Thm_OAI_UniversalTensorSquare_sg1338

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [7,7,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1388 _root_.OAI.UniversalTensorSquare.sg1338

end UniversalTensorSquare
end
end OAI
