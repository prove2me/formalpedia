-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg181
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:30:10.870212+00:00
-- url     : https://prove2.me/submissions/8d15ab06-c8a4-49a2-a713-6250cd17c2dc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_bd.hex_9d.Thm_OAI_UniversalTensorSquare_sg71

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,1,1,1] [2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg71

end UniversalTensorSquare
end
end OAI
