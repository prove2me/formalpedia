-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25615
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:46.963991+00:00
-- url     : https://prove2.me/submissions/54db2076-8ec4-457c-b559-b34837116461

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_eb.hex_07.Thm_OAI_UniversalTensorSquare_sg8465
import Theorems.hex_cc.hex_d4.Thm_OAI_UniversalTensorSquare_sg10351

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,6,5,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8465 _root_.OAI.UniversalTensorSquare.sg10351

end UniversalTensorSquare
end
end OAI
