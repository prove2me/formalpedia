-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2072
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:30.392488+00:00
-- url     : https://prove2.me/submissions/0a4a0a8c-9afe-41b9-bb4a-7dd93c503acd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,1,1,1,1,1,1] [13] :=
  (rowSquare_trivial [4,3,1,1,1,1,1,1] (by decide))

end UniversalTensorSquare
end
end OAI
