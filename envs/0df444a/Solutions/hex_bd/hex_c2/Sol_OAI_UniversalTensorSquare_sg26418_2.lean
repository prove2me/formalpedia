-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26418
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:33:09.085524+00:00
-- url     : https://prove2.me/submissions/d6fd2ea0-8ec6-48d4-89f2-5f3d45b5a38f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e1.hex_28.Thm_OAI_UniversalTensorSquare_sg8444
import Theorems.hex_3f.hex_b9.Thm_OAI_UniversalTensorSquare_sg10236

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,5,3,2,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8444 _root_.OAI.UniversalTensorSquare.sg10236

end UniversalTensorSquare
end
end OAI
