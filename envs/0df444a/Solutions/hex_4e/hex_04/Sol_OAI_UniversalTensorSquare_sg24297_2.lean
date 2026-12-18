-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24297
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:41:31.782573+00:00
-- url     : https://prove2.me/submissions/246bc66f-31e7-4b38-979d-af6d0008d7fb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ec.hex_42.Thm_OAI_UniversalTensorSquare_sg5129
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_42.hex_0c.Thm_OAI_UniversalTensorSquare_sg10389

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,6,2,2,2,2,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [8,2,2,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5129 _root_.OAI.UniversalTensorSquare.sg6
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10389

end UniversalTensorSquare
end
end OAI
