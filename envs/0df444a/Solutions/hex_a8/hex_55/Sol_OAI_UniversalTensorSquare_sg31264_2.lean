-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31264
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:51.869323+00:00
-- url     : https://prove2.me/submissions/d5ba283f-b346-4dc0-8c85-cbb2a2328274

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a3.hex_03.Thm_OAI_UniversalTensorSquare_sg8660
import Theorems.hex_c9.hex_c6.Thm_OAI_UniversalTensorSquare_sg9845

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,10,5,3,2,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8660 _root_.OAI.UniversalTensorSquare.sg9845

end UniversalTensorSquare
end
end OAI
