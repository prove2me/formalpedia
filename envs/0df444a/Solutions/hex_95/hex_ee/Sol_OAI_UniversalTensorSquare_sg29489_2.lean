-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29489
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:34.475372+00:00
-- url     : https://prove2.me/submissions/1490f552-d7da-42eb-af64-85944ce59f9f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_12.hex_19.Thm_OAI_UniversalTensorSquare_sg8446
import Theorems.hex_ab.hex_01.Thm_OAI_UniversalTensorSquare_sg10479

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,5,5,4,3,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8446 _root_.OAI.UniversalTensorSquare.sg10479

end UniversalTensorSquare
end
end OAI
