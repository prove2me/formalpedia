-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6823
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:29.275278+00:00
-- url     : https://prove2.me/submissions/ecd79a3a-4bc0-4eeb-8790-ab32f0434c47

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_72.hex_22.Thm_OAI_UniversalTensorSquare_sg590
import Theorems.hex_6c.hex_8c.Thm_OAI_UniversalTensorSquare_sg1425

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,2,1,1,1,1,1,1,1] [5,5,5,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg590 _root_.OAI.UniversalTensorSquare.sg1425

end UniversalTensorSquare
end
end OAI
