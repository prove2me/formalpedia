-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38464
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:47.637989+00:00
-- url     : https://prove2.me/submissions/9d5085fc-d73b-49ab-9e32-9aea28d1e41f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ae.hex_3d.Thm_OAI_UniversalTensorSquare_sg20506
import Theorems.hex_2f.hex_a6.Thm_OAI_UniversalTensorSquare_sg17457

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,6,6,6,4,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20506 _root_.OAI.UniversalTensorSquare.sg17457

end UniversalTensorSquare
end
end OAI
