-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11971
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:26.056347+00:00
-- url     : https://prove2.me/submissions/a3ee6dc8-544e-4408-b8e1-ddaf3e22ab66

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_d3.hex_78.Thm_OAI_UniversalTensorSquare_sg765
import Theorems.hex_04.hex_9a.Thm_OAI_UniversalTensorSquare_sg2056

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,5,3,3,2,2,2,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [4,3,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg765
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2056

end UniversalTensorSquare
end
end OAI
