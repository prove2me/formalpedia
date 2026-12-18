-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6900
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:30.110116+00:00
-- url     : https://prove2.me/submissions/535f144c-6823-4bf8-a119-00ddb74c39cb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e3.hex_c2.Thm_OAI_UniversalTensorSquare_sg1682
import Theorems.hex_b5.hex_3f.Thm_OAI_UniversalTensorSquare_sg383

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,3,2,1,1,1,1,1,1] [5,5,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1682 _root_.OAI.UniversalTensorSquare.sg383

end UniversalTensorSquare
end
end OAI
