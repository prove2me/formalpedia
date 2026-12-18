-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8282
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:49:45.201451+00:00
-- url     : https://prove2.me/submissions/198e58d8-cc72-4fcd-83d5-58191259bd75

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d8.hex_ea.Thm_OAI_UniversalTensorSquare_sg1287
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1,1] [7,7,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1287 _root_.OAI.UniversalTensorSquare.sg998

end UniversalTensorSquare
end
end OAI
