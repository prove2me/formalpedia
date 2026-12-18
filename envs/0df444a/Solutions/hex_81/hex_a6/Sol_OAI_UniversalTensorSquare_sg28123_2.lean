-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28123
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:21.032731+00:00
-- url     : https://prove2.me/submissions/27dbd764-0b1e-4daf-9bad-ad2186d4e77b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_88.hex_8c.Thm_OAI_UniversalTensorSquare_sg8466
import Theorems.hex_a3.hex_75.Thm_OAI_UniversalTensorSquare_sg10410

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,5,4,4,4,4,3,3,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8466 _root_.OAI.UniversalTensorSquare.sg10410

end UniversalTensorSquare
end
end OAI
