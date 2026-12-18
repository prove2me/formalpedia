-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24072
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:26:44.087816+00:00
-- url     : https://prove2.me/submissions/2b3a1d55-36d0-4fd5-ab38-3c748feed2b1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8648
import Theorems.hex_14.hex_7e.Thm_OAI_UniversalTensorSquare_sg9740

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,6,3,3,3,3,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8648 _root_.OAI.UniversalTensorSquare.sg9740

end UniversalTensorSquare
end
end OAI
