-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg65
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:17.12246+00:00
-- url     : https://prove2.me/submissions/be20bf3b-922e-4e52-affd-456a69097363

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2,2,2] [6] :=
  (rowSquare_trivial [2,2,2] (by decide))

end UniversalTensorSquare
end
end OAI
