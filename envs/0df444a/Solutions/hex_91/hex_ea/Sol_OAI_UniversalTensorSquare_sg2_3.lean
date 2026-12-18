-- Prove2me | solution 3 for OAI.UniversalTensorSquare.sg2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:55.350797+00:00
-- url     : https://prove2.me/submissions/cd5329fb-086d-4d72-b046-84f04fafa576

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2] [2] :=
  (rowSquare_trivial [2] (by decide))

end UniversalTensorSquare
end
end OAI
