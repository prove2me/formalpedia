-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11920
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:22.182854+00:00
-- url     : https://prove2.me/submissions/2ef759ce-6e2d-48fc-956a-36f70458574c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_98.hex_5e.Thm_OAI_UniversalTensorSquare_sg779
import Theorems.hex_33.hex_ee.Thm_OAI_UniversalTensorSquare_sg2048

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,4,3,2,2,2,2,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [6,4,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg779
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2048

end UniversalTensorSquare
end
end OAI
