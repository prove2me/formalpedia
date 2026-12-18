-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7915
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:17.258087+00:00
-- url     : https://prove2.me/submissions/65a27887-df6b-4ae9-bb5a-17d6c4618340

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_5e.hex_b1.Thm_OAI_UniversalTensorSquare_sg749
import Theorems.hex_2f.hex_96.Thm_OAI_UniversalTensorSquare_sg489

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,2,2,2,1,1] [6,5,3,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,2,1,1,1,1,1] [7,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg749
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg489

end UniversalTensorSquare
end
end OAI
