-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18916
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:06.929956+00:00
-- url     : https://prove2.me/submissions/708fcc8e-e238-498a-9e00-5c2a5ad30133

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_58.hex_33.Thm_OAI_UniversalTensorSquare_sg6469
import Theorems.hex_01.hex_45.Thm_OAI_UniversalTensorSquare_sg1755

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,4,3,2,2,1,1,1,1,1,1,1] [4,4,3,3,3,3,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6469 _root_.OAI.UniversalTensorSquare.sg1755

end UniversalTensorSquare
end
end OAI
