-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30338
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:18.463012+00:00
-- url     : https://prove2.me/submissions/9efe9a55-cbd8-4d55-b65b-0053ba14972f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_40.hex_e0.Thm_OAI_UniversalTensorSquare_sg12688
import Theorems.hex_ce.hex_d5.Thm_OAI_UniversalTensorSquare_sg5275

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,6,4,2,2,2,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12688 _root_.OAI.UniversalTensorSquare.sg5275

end UniversalTensorSquare
end
end OAI
