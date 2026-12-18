-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg55
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:17.082028+00:00
-- url     : https://prove2.me/submissions/4ecc49dc-a8f5-4a59-a2d1-a31ee6ea273f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2,2,1,1] [2,2,2] :=
  (@rowSquare_short [2,2,1,1] [2,2,2] 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

end UniversalTensorSquare
end
end OAI
