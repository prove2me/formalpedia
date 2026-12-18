-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24075
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:35:06.530248+00:00
-- url     : https://prove2.me/submissions/fb77e944-74be-4429-884c-84b8fb773646

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_26.hex_ea.Thm_OAI_UniversalTensorSquare_sg5422
import Theorems.hex_e1.hex_36.Thm_OAI_UniversalTensorSquare_sg9319

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,6,4,3,3,3,3,3,3] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [4,4,4,3,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5422
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9319

end UniversalTensorSquare
end
end OAI
