-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg49
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:12.666018+00:00
-- url     : https://prove2.me/submissions/dca5c64a-4e47-49f5-b59a-07bbbb7db67a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5] [5] :=
  (rowSquare_trivial [5] (by decide))

end UniversalTensorSquare
end
end OAI
