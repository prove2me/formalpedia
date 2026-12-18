-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg248
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:19.408331+00:00
-- url     : https://prove2.me/submissions/6013ab1b-60ff-4084-ae54-b4b6cd3c5e65

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2,2,1,1,1,1] [8] :=
  (rowSquare_trivial [2,2,1,1,1,1] (by decide))

end UniversalTensorSquare
end
end OAI
