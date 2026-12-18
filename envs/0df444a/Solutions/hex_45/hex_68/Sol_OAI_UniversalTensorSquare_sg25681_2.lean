-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25681
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:27.437393+00:00
-- url     : https://prove2.me/submissions/e8b52938-0af5-4344-ac79-7d89e985179c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_34.hex_ce.Thm_OAI_UniversalTensorSquare_sg8418
import Theorems.hex_93.hex_5d.Thm_OAI_UniversalTensorSquare_sg10290

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,5,4,3,3,3,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8418 _root_.OAI.UniversalTensorSquare.sg10290

end UniversalTensorSquare
end
end OAI
