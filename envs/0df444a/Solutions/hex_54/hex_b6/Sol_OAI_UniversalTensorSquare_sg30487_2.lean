-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30487
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:46:56.250219+00:00
-- url     : https://prove2.me/submissions/b995f4a8-daf3-4358-8812-349d16b14388

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_82.hex_cd.Thm_OAI_UniversalTensorSquare_sg12
import Theorems.hex_c4.hex_b1.Thm_OAI_UniversalTensorSquare_sg5276
import Theorems.hex_39.hex_40.Thm_OAI_UniversalTensorSquare_sg8535

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,7,3,3,3,2,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,3,2,1,1,1,1,1,1] [10,4,3,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12 _root_.OAI.UniversalTensorSquare.sg5276
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8535

end UniversalTensorSquare
end
end OAI
