-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7658
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:02.352058+00:00
-- url     : https://prove2.me/submissions/19b80bdd-2e85-4f25-b6f0-cd2f85e825d0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_78.Thm_OAI_UniversalTensorSquare_sg899
import Theorems.hex_46.hex_fb.Thm_OAI_UniversalTensorSquare_sg1008

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [6,6,4,4] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg899 _root_.OAI.UniversalTensorSquare.sg1008

end UniversalTensorSquare
end
end OAI
