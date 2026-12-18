-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31856
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:08.460989+00:00
-- url     : https://prove2.me/submissions/4399c5aa-8525-412d-902f-a8c474217789

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ec.hex_91.Thm_OAI_UniversalTensorSquare_sg12702
import Theorems.hex_eb.hex_33.Thm_OAI_UniversalTensorSquare_sg5023

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [14,6,5,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12702 _root_.OAI.UniversalTensorSquare.sg5023

end UniversalTensorSquare
end
end OAI
