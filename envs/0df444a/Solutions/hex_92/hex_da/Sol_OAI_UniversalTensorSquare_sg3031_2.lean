-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3031
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:21.2111+00:00
-- url     : https://prove2.me/submissions/4045dca6-7713-41a4-9b31-a063ab6ea839

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_5c.hex_71.Thm_OAI_UniversalTensorSquare_sg1893

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,2,1] [5,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg1893

end UniversalTensorSquare
end
end OAI
