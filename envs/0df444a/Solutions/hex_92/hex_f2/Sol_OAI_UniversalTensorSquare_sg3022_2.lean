-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3022
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:21.042104+00:00
-- url     : https://prove2.me/submissions/62cd25be-fee4-421e-b135-3c02fa3d33c0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_72.hex_e8.Thm_OAI_UniversalTensorSquare_sg1032

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,2,1] [4,4,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10 _root_.OAI.UniversalTensorSquare.sg1032

end UniversalTensorSquare
end
end OAI
