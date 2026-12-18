-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30991
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:35.948386+00:00
-- url     : https://prove2.me/submissions/924910c7-6e41-4558-814f-73a791e1b31e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_9e.Thm_OAI_UniversalTensorSquare_sg11469
import Theorems.hex_fe.hex_6f.Thm_OAI_UniversalTensorSquare_sg6996

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,6,2,2,2,2,2,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11469 _root_.OAI.UniversalTensorSquare.sg6996

end UniversalTensorSquare
end
end OAI
