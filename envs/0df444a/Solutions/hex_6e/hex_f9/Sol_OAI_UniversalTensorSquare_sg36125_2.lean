-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36125
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:13:25.555525+00:00
-- url     : https://prove2.me/submissions/4facaa96-f21a-49e7-a488-eb658738a0d9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_27.hex_cb.Thm_OAI_UniversalTensorSquare_sg20531
import Theorems.hex_9a.hex_f7.Thm_OAI_UniversalTensorSquare_sg17305

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,8,5,5,4,4,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20531 _root_.OAI.UniversalTensorSquare.sg17305

end UniversalTensorSquare
end
end OAI
