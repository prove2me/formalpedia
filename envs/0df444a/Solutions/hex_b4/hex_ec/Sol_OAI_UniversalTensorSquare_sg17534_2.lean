-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg17534
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:34.868851+00:00
-- url     : https://prove2.me/submissions/c087b4af-181c-4055-87c9-89b23f5794cc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c1.hex_10.Thm_OAI_UniversalTensorSquare_sg3581
import Theorems.hex_4b.hex_c8.Thm_OAI_UniversalTensorSquare_sg4197

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,3,3,2,2,1,1,1,1,1,1,1,1,1] [8,7,6,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3581 _root_.OAI.UniversalTensorSquare.sg4197

end UniversalTensorSquare
end
end OAI
