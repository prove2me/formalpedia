-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25067
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:16.134331+00:00
-- url     : https://prove2.me/submissions/f9a5f21a-6b49-46a8-9d55-a55e89b17d2f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_1a.hex_5c.Thm_OAI_UniversalTensorSquare_sg5579
import Theorems.hex_1e.hex_c7.Thm_OAI_UniversalTensorSquare_sg11737

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,7,6,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,1,1,1,1,1,1,1,1] [7,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg5579
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11737

end UniversalTensorSquare
end
end OAI
