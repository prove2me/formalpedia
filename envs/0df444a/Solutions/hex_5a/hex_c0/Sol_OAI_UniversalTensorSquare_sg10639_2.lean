-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10639
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:53.148837+00:00
-- url     : https://prove2.me/submissions/631ba602-cf8e-4e6c-ae7d-ea76a4b93531

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_91.Thm_OAI_UniversalTensorSquare_sg1750
import Theorems.hex_39.hex_33.Thm_OAI_UniversalTensorSquare_sg1000

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,1,1,1,1,1,1,1,1,1,1] [5,4,4,4,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1750 _root_.OAI.UniversalTensorSquare.sg1000

end UniversalTensorSquare
end
end OAI
