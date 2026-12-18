-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21810
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:57:55.077992+00:00
-- url     : https://prove2.me/submissions/6b6d49c6-9215-4523-bd42-87929c34775b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fe.hex_ea.Thm_OAI_UniversalTensorSquare_sg6309
import Theorems.hex_5f.hex_a6.Thm_OAI_UniversalTensorSquare_sg7353

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,6,5,4,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6309 _root_.OAI.UniversalTensorSquare.sg7353

end UniversalTensorSquare
end
end OAI
