-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21684
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:48:09.268508+00:00
-- url     : https://prove2.me/submissions/34b83698-8fb0-448e-a0e7-6ab24358b368

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_e8.hex_1b.Thm_OAI_UniversalTensorSquare_sg6151
import Theorems.hex_b4.hex_cf.Thm_OAI_UniversalTensorSquare_sg6187

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,5,5,5,5,3,3,3,2] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1] [4,2,2,2,2,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg6151
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6187

end UniversalTensorSquare
end
end OAI
