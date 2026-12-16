-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4215
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:22:25.012273+00:00
-- url     : https://prove2.me/submissions/fcb829eb-041c-4447-b51d-77cbd191105f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_23.hex_43.Thm_OAI_UniversalTensorSquare_sg475
import Theorems.hex_e6.hex_d5.Thm_OAI_UniversalTensorSquare_sg178

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,3,2,1] [3,3,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg475 _root_.OAI.UniversalTensorSquare.sg178

end UniversalTensorSquare
end
end OAI
