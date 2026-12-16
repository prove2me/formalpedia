-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1750
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:39.39697+00:00
-- url     : https://prove2.me/submissions/48891391-8db2-4c9a-996e-61f388cc6fcb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,1,1,1,1,1,1] [3,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg1332

end UniversalTensorSquare
end
end OAI
