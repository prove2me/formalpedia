-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg217
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:18.688959+00:00
-- url     : https://prove2.me/submissions/903f70f1-c157-4b4b-8681-59b461a463bc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3] [7] :=
  (rowSquare_trivial [4,3] (by decide))

end UniversalTensorSquare
end
end OAI
