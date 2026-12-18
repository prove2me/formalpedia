-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg44
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:12.652527+00:00
-- url     : https://prove2.me/submissions/6e94fee8-0405-4cd6-9bf7-589c4e5fe453

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,2] [5] :=
  (rowSquare_trivial [3,2] (by decide))

end UniversalTensorSquare
end
end OAI
