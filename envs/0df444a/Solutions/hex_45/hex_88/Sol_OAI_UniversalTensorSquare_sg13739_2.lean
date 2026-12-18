-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13739
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:55.694487+00:00
-- url     : https://prove2.me/submissions/a7ea5d7f-6862-4d64-bc97-9115cc442f8c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_73.hex_38.Thm_OAI_UniversalTensorSquare_sg3655
import Theorems.hex_f4.hex_29.Thm_OAI_UniversalTensorSquare_sg1895

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,3,2,2,1,1,1,1,1,1,1,1,1] [6,6,5,5,5] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3655 _root_.OAI.UniversalTensorSquare.sg1895

end UniversalTensorSquare
end
end OAI
