-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10410
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:51.084483+00:00
-- url     : https://prove2.me/submissions/872f9e91-47cf-4eb0-a085-48671dc8aae4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_18.hex_0e.Thm_OAI_UniversalTensorSquare_sg1340
import Theorems.hex_f6.hex_61.Thm_OAI_UniversalTensorSquare_sg1349

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,7,4,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1340 _root_.OAI.UniversalTensorSquare.sg1349

end UniversalTensorSquare
end
end OAI
