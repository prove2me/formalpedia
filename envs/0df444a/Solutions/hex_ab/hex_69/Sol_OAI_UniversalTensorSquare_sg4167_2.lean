-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4167
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:22:24.84252+00:00
-- url     : https://prove2.me/submissions/bf319f7f-a45b-42ce-a719-3a059d2e6f88

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_77.hex_9b.Thm_OAI_UniversalTensorSquare_sg748
import Theorems.hex_b4.hex_5b.Thm_OAI_UniversalTensorSquare_sg92

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,2,1,1,1,1] [2,2,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg748 _root_.OAI.UniversalTensorSquare.sg92

end UniversalTensorSquare
end
end OAI
