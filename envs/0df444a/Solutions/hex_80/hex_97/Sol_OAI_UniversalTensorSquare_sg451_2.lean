-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg451
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:32:41.106091+00:00
-- url     : https://prove2.me/submissions/7ba6f8ac-6b6f-425c-90d8-40c89cda0ea9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f5.hex_af.Thm_OAI_UniversalTensorSquare_sg7
import Theorems.hex_b4.hex_5b.Thm_OAI_UniversalTensorSquare_sg92

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,1,1,1,1,1,1] [6,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7 _root_.OAI.UniversalTensorSquare.sg92

end UniversalTensorSquare
end
end OAI
