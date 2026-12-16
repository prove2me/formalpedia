-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3420
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:58.013263+00:00
-- url     : https://prove2.me/submissions/0cc84caa-55a9-4454-a6fc-a6a3f259b19d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c5.hex_b7.Thm_OAI_UniversalTensorSquare_sg834
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,3,2] [3,3,3,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg834 _root_.OAI.UniversalTensorSquare.sg32

end UniversalTensorSquare
end
end OAI
