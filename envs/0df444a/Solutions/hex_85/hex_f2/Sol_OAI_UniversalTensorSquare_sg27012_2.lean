-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27012
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:17.831507+00:00
-- url     : https://prove2.me/submissions/130ea772-57d7-44a0-bcf8-ca7595c3cfde

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_c8.Thm_OAI_UniversalTensorSquare_sg958
import Theorems.hex_da.hex_15.Thm_OAI_UniversalTensorSquare_sg21135

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,3,3,3,3,3,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg958 _root_.OAI.UniversalTensorSquare.sg21135

end UniversalTensorSquare
end
end OAI
