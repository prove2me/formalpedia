-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12126
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:37.084344+00:00
-- url     : https://prove2.me/submissions/f5a43515-f81f-4d55-9da0-cff5e03edca5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_2e.hex_c7.Thm_OAI_UniversalTensorSquare_sg241
import Theorems.hex_d2.hex_b4.Thm_OAI_UniversalTensorSquare_sg2548

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [7,5,2,2,2,2,2,1,1] := by
  have h12 : RowSquare [4,2,1,1,1,1] [6,4] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg241
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2548

end UniversalTensorSquare
end
end OAI
