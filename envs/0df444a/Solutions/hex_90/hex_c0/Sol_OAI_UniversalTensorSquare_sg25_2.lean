-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:12.061923+00:00
-- url     : https://prove2.me/submissions/0b4972e7-655e-487e-8e33-b9a40b61e26e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2,1,1,1] [5] :=
  (rowSquare_trivial [2,1,1,1] (by decide))

end UniversalTensorSquare
end
end OAI
