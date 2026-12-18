-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10250
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:42.420418+00:00
-- url     : https://prove2.me/submissions/cbd7333f-5297-46cf-a842-e4e5c05e3a7d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_65.hex_e0.Thm_OAI_UniversalTensorSquare_sg6906

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,3,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6906

end UniversalTensorSquare
end
end OAI
