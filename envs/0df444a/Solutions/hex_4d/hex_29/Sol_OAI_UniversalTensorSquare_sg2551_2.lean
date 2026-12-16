-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2551
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:05:08.748212+00:00
-- url     : https://prove2.me/submissions/389112b8-6749-493a-92a6-624108488252

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_50.Thm_OAI_UniversalTensorSquare_sg179
import Theorems.hex_bc.hex_b5.Thm_OAI_UniversalTensorSquare_sg180

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,1,1,1,1,1,1] [4,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg179 _root_.OAI.UniversalTensorSquare.sg180

end UniversalTensorSquare
end
end OAI
