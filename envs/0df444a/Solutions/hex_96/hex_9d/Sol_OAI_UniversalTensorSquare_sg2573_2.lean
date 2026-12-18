-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2573
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:30.511627+00:00
-- url     : https://prove2.me/submissions/972186c3-d110-4bbe-bb5a-be2dac9523ec

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,1,1,1,1,1,1] [14] :=
  (rowSquare_trivial [4,4,1,1,1,1,1,1] (by decide))

end UniversalTensorSquare
end
end OAI
