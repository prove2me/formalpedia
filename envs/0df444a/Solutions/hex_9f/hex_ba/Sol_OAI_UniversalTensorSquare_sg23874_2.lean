-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23874
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:59.156106+00:00
-- url     : https://prove2.me/submissions/1f3da0fe-5487-49ef-a9bd-40a87099ee24

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_12.hex_19.Thm_OAI_UniversalTensorSquare_sg8446
import Theorems.hex_55.hex_02.Thm_OAI_UniversalTensorSquare_sg10180

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,5,4,4,4,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8446 _root_.OAI.UniversalTensorSquare.sg10180

end UniversalTensorSquare
end
end OAI
