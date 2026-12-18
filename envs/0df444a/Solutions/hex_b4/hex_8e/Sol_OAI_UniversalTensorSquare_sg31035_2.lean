-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31035
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:36.789015+00:00
-- url     : https://prove2.me/submissions/a2002761-f0c3-4fe5-8a61-dea3c93a9487

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a9.hex_b5.Thm_OAI_UniversalTensorSquare_sg8423
import Theorems.hex_ef.hex_20.Thm_OAI_UniversalTensorSquare_sg10492

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,6,4,3,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8423 _root_.OAI.UniversalTensorSquare.sg10492

end UniversalTensorSquare
end
end OAI
