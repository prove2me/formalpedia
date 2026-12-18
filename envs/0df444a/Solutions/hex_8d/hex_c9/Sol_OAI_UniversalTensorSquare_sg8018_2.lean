-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8018
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:49:45.07076+00:00
-- url     : https://prove2.me/submissions/66729259-4930-4211-bd9d-7f8f976c12b3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2f.hex_33.Thm_OAI_UniversalTensorSquare_sg915
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,3,2,2,2] [4,4,4,4,4] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg915 _root_.OAI.UniversalTensorSquare.sg1001

end UniversalTensorSquare
end
end OAI
