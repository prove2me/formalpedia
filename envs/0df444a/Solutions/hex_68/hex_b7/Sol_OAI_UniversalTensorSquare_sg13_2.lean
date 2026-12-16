-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:27:14.230575+00:00
-- url     : https://prove2.me/submissions/d7abce02-0d7e-4145-915e-10976d239d42

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2,2] [1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg1

end UniversalTensorSquare
end
end OAI
