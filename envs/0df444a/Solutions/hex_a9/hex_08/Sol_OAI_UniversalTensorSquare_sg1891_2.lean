-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1891
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:58.23448+00:00
-- url     : https://prove2.me/submissions/3a0a391b-d135-4008-a355-097217d7b360

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e6.hex_d5.Thm_OAI_UniversalTensorSquare_sg178
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,2,2,1] [2,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg178 _root_.OAI.UniversalTensorSquare.sg32

end UniversalTensorSquare
end
end OAI
