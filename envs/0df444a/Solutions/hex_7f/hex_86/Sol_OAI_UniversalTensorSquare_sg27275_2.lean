-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27275
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:36.26355+00:00
-- url     : https://prove2.me/submissions/eb29c7a9-81b6-493f-995f-52259e57dba7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9d.hex_90.Thm_OAI_UniversalTensorSquare_sg6900
import Theorems.hex_b7.hex_c4.Thm_OAI_UniversalTensorSquare_sg11501

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,5,5,4,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6900 _root_.OAI.UniversalTensorSquare.sg11501

end UniversalTensorSquare
end
end OAI
