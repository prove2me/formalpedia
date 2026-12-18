-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9840
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:27.742156+00:00
-- url     : https://prove2.me/submissions/fcc311a7-29eb-44da-b904-32152a5afdad

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_b3.Thm_OAI_UniversalTensorSquare_sg1378
import Theorems.hex_41.hex_42.Thm_OAI_UniversalTensorSquare_sg1336

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,5,5,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1378 _root_.OAI.UniversalTensorSquare.sg1336

end UniversalTensorSquare
end
end OAI
