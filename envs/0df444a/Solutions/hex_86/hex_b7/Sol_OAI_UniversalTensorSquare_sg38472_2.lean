-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38472
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:49.412483+00:00
-- url     : https://prove2.me/submissions/e3cc02ac-9b0c-4161-89c2-7c952dd8f0b7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_9e.Thm_OAI_UniversalTensorSquare_sg20508
import Theorems.hex_2f.hex_a6.Thm_OAI_UniversalTensorSquare_sg17457

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,6,6,6,5,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20508 _root_.OAI.UniversalTensorSquare.sg17457

end UniversalTensorSquare
end
end OAI
