-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2586
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:19:49.663363+00:00
-- url     : https://prove2.me/submissions/a11cc939-b198-4089-871d-0d0198ddde18

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,3,1,1,1,1,1,1] [4,4,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10 _root_.OAI.UniversalTensorSquare.sg998

end UniversalTensorSquare
end
end OAI
