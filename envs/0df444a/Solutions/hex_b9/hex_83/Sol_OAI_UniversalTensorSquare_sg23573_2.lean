-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23573
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:00.343651+00:00
-- url     : https://prove2.me/submissions/ffe4088d-2872-4025-8a4e-618e284a8a98

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_30.hex_15.Thm_OAI_UniversalTensorSquare_sg10105
import Theorems.hex_79.hex_59.Thm_OAI_UniversalTensorSquare_sg6222

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,10,4,3,2,2,2,2,2,2,1] [10,10,3,3,3,2,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10105 _root_.OAI.UniversalTensorSquare.sg6222

end UniversalTensorSquare
end
end OAI
