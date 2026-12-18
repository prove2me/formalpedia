-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10214
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:01:57.655518+00:00
-- url     : https://prove2.me/submissions/01339d8c-123b-456d-8ddf-9467ae9235ff

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_24.Thm_OAI_UniversalTensorSquare_sg1329
import Theorems.hex_94.hex_1c.Thm_OAI_UniversalTensorSquare_sg1335

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [5,4,3,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1329 _root_.OAI.UniversalTensorSquare.sg1335

end UniversalTensorSquare
end
end OAI
