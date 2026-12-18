-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8555
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:50:38.607858+00:00
-- url     : https://prove2.me/submissions/aeab7b48-302f-4ac4-85f1-d0ae153b7135

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_83.hex_7f.Thm_OAI_UniversalTensorSquare_sg999
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1,1] [4,4,4,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg999 _root_.OAI.UniversalTensorSquare.sg1332

end UniversalTensorSquare
end
end OAI
