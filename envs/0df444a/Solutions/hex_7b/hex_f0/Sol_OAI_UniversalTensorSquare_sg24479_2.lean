-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24479
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:26.066192+00:00
-- url     : https://prove2.me/submissions/e0a81ceb-8354-43db-914b-74e62c8fcf7a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2f.hex_3d.Thm_OAI_UniversalTensorSquare_sg4748
import Theorems.hex_3d.hex_87.Thm_OAI_UniversalTensorSquare_sg12932

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,7,6,4,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4748 _root_.OAI.UniversalTensorSquare.sg12932

end UniversalTensorSquare
end
end OAI
