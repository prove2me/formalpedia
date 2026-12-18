-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21948
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:58:24.744478+00:00
-- url     : https://prove2.me/submissions/1d2fbacd-698c-40c1-bf90-61e9f60bdedc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fe.hex_ea.Thm_OAI_UniversalTensorSquare_sg6309
import Theorems.hex_af.hex_b5.Thm_OAI_UniversalTensorSquare_sg7331

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,6,5,4,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6309 _root_.OAI.UniversalTensorSquare.sg7331

end UniversalTensorSquare
end
end OAI
