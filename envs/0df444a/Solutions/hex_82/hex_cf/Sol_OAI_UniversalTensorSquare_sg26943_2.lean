-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26943
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:12.972895+00:00
-- url     : https://prove2.me/submissions/c541e242-3cc3-434c-80c2-47f0895beecf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_88.hex_8c.Thm_OAI_UniversalTensorSquare_sg8466
import Theorems.hex_22.hex_35.Thm_OAI_UniversalTensorSquare_sg10228

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,7,4,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8466 _root_.OAI.UniversalTensorSquare.sg10228

end UniversalTensorSquare
end
end OAI
