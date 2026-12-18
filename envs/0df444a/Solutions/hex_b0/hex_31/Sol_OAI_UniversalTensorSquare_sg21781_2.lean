-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21781
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:57:08.183387+00:00
-- url     : https://prove2.me/submissions/92908633-36ed-4b57-9ce9-8e79761526ca

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6c.hex_42.Thm_OAI_UniversalTensorSquare_sg6154
import Theorems.hex_9f.hex_ca.Thm_OAI_UniversalTensorSquare_sg7656

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,5,5,4,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6154 _root_.OAI.UniversalTensorSquare.sg7656

end UniversalTensorSquare
end
end OAI
