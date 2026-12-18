-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26060
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:31:52.912862+00:00
-- url     : https://prove2.me/submissions/a5d10e3d-b005-4c58-a5c4-863e79e04b45

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_69.hex_a6.Thm_OAI_UniversalTensorSquare_sg8721
import Theorems.hex_7f.hex_50.Thm_OAI_UniversalTensorSquare_sg9548

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,5,4,4,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8721 _root_.OAI.UniversalTensorSquare.sg9548

end UniversalTensorSquare
end
end OAI
