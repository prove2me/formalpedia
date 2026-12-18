-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31423
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:53.101788+00:00
-- url     : https://prove2.me/submissions/56f4f3c9-d7f3-4f78-ad6a-d648468b6647

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8648
import Theorems.hex_c4.hex_4a.Thm_OAI_UniversalTensorSquare_sg9997

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,10,6,6,4,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8648 _root_.OAI.UniversalTensorSquare.sg9997

end UniversalTensorSquare
end
end OAI
