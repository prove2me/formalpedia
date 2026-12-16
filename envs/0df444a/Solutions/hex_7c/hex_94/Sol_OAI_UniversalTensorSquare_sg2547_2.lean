-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2547
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:05:08.126329+00:00
-- url     : https://prove2.me/submissions/65f509a6-3f89-4a0f-9f0f-4d9ae695ee05

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e6.hex_d5.Thm_OAI_UniversalTensorSquare_sg178
import Theorems.hex_5a.hex_50.Thm_OAI_UniversalTensorSquare_sg179

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,1,1,1,1,1,1] [3,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg178 _root_.OAI.UniversalTensorSquare.sg179

end UniversalTensorSquare
end
end OAI
