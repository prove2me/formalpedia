-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22128
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:08.292789+00:00
-- url     : https://prove2.me/submissions/5f3b2d2c-07a0-453c-8073-c6a35d00a841

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_c1.hex_f4.Thm_OAI_UniversalTensorSquare_sg5605
import Theorems.hex_6a.hex_06.Thm_OAI_UniversalTensorSquare_sg6778

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,6,6,4,4,3,3,3,1] := by
  have h12 : RowSquare [6,5,2,1,1,1,1,1,1] [5,2,2,2,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg5605
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6778

end UniversalTensorSquare
end
end OAI
