-- Prove2me | solution 3 for OAI.UniversalTensorSquare.sg3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:55.366114+00:00
-- url     : https://prove2.me/submissions/b8e64f62-a07b-4014-a502-6d831cbe04db

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [1,1,1] [3] :=
  (rowSquare_trivial [1,1,1] (by decide))

end UniversalTensorSquare
end
end OAI
