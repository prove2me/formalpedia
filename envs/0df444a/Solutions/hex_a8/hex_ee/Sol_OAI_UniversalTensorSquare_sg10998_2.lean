-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10998
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:01.073274+00:00
-- url     : https://prove2.me/submissions/4b5a81dc-cb79-4238-b2fc-d4c75da200a4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_05.Thm_OAI_UniversalTensorSquare_sg1637
import Theorems.hex_98.hex_5e.Thm_OAI_UniversalTensorSquare_sg779

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,2,2,2,2,1] [8,3,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1637 _root_.OAI.UniversalTensorSquare.sg779

end UniversalTensorSquare
end
end OAI
