-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24863
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:41:47.365555+00:00
-- url     : https://prove2.me/submissions/f045a508-bdad-4526-a142-62cc9e971b92

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ec.hex_42.Thm_OAI_UniversalTensorSquare_sg5129
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_cb.hex_79.Thm_OAI_UniversalTensorSquare_sg10388

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,5,2,2,2,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [7,3,2,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5129 _root_.OAI.UniversalTensorSquare.sg5
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10388

end UniversalTensorSquare
end
end OAI
