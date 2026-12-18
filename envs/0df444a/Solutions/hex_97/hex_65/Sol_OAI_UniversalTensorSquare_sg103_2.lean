-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg103
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:17.914341+00:00
-- url     : https://prove2.me/submissions/2a90941c-e1a5-41b1-b21b-48b82023d89a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,2] [6] :=
  (rowSquare_trivial [4,2] (by decide))

end UniversalTensorSquare
end
end OAI
