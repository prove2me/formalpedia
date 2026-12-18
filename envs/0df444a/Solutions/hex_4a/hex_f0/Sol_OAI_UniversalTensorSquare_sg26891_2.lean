-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26891
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:58:38.627568+00:00
-- url     : https://prove2.me/submissions/afed7aed-c6fe-43d5-a698-77b45640b28f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ec.hex_15.Thm_OAI_UniversalTensorSquare_sg8457
import Theorems.hex_e1.hex_ec.Thm_OAI_UniversalTensorSquare_sg10336

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,5,5,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8457 _root_.OAI.UniversalTensorSquare.sg10336

end UniversalTensorSquare
end
end OAI
