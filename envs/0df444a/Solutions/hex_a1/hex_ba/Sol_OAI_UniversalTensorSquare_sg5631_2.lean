-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg5631
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:26:39.529492+00:00
-- url     : https://prove2.me/submissions/b204da14-fcc8-427d-a1d4-e2ab728d7bf7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_53.hex_06.Thm_OAI_UniversalTensorSquare_sg373
import Theorems.hex_13.hex_f1.Thm_OAI_UniversalTensorSquare_sg909

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,1,1,1,1,1,1,1,1] [7,7,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg373 _root_.OAI.UniversalTensorSquare.sg909

end UniversalTensorSquare
end
end OAI
