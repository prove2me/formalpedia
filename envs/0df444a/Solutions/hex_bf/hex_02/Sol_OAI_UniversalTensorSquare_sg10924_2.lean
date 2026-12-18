-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10924
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:49:59.764355+00:00
-- url     : https://prove2.me/submissions/3d4bce13-bb33-4d7b-a248-abaa22ac6b48

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f6.hex_c6.Thm_OAI_UniversalTensorSquare_sg1639
import Theorems.hex_98.hex_5e.Thm_OAI_UniversalTensorSquare_sg779

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,2,2,2,2,1] [7,3,2,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1639 _root_.OAI.UniversalTensorSquare.sg779

end UniversalTensorSquare
end
end OAI
