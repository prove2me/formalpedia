-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6458
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:02.75426+00:00
-- url     : https://prove2.me/submissions/6865556b-3977-44f7-9f50-68f852e33899

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_d0.hex_b7.Thm_OAI_UniversalTensorSquare_sg120

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,3,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [4,3,2,1,1,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg120

end UniversalTensorSquare
end
end OAI
