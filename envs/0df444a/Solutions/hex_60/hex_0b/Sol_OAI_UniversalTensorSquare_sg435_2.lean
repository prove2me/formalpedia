-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg435
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:32:38.45487+00:00
-- url     : https://prove2.me/submissions/da0c1d54-e3a0-4803-bfb1-860ab52bb502

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_65.hex_08.Thm_OAI_UniversalTensorSquare_sg49
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2,2,1,1,1,1,1] [6,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg49 _root_.OAI.UniversalTensorSquare.sg13

end UniversalTensorSquare
end
end OAI
