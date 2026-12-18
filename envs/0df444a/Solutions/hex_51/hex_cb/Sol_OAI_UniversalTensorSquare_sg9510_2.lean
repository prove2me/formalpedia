-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9510
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:54:21.645469+00:00
-- url     : https://prove2.me/submissions/5515df03-7fcd-4d0b-aa34-1b582163a14d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6c.hex_8c.Thm_OAI_UniversalTensorSquare_sg1425
import Theorems.hex_f1.hex_24.Thm_OAI_UniversalTensorSquare_sg1329

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [5,5,4,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1425 _root_.OAI.UniversalTensorSquare.sg1329

end UniversalTensorSquare
end
end OAI
