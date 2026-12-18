-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30506
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:45:41.676646+00:00
-- url     : https://prove2.me/submissions/72267001-9a0d-4044-87cd-ee9012f6c50e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_ba.Thm_OAI_UniversalTensorSquare_sg8
import Theorems.hex_39.hex_40.Thm_OAI_UniversalTensorSquare_sg8535
import Theorems.hex_6b.hex_4a.Thm_OAI_UniversalTensorSquare_sg5488

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,7,4,3,2,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,6,2,2,1,1,1,1,1,1,1,1] [8,3,3,2,2,2,2,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8 _root_.OAI.UniversalTensorSquare.sg8535
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5488

end UniversalTensorSquare
end
end OAI
