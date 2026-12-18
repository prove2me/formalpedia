-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29680
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:04.665227+00:00
-- url     : https://prove2.me/submissions/90ed354c-65fd-4df1-bb58-1a542278337a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_83.Thm_OAI_UniversalTensorSquare_sg8477
import Theorems.hex_e9.hex_55.Thm_OAI_UniversalTensorSquare_sg10223

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,5,4,4,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8477 _root_.OAI.UniversalTensorSquare.sg10223

end UniversalTensorSquare
end
end OAI
