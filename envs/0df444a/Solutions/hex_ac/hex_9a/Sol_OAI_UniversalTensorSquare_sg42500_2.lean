-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42500
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:33:50.018008+00:00
-- url     : https://prove2.me/submissions/deee3316-2e2d-4cd1-925f-12eb9317ed51

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_a1.hex_08.Thm_OAI_UniversalTensorSquare_sg14576
import Theorems.hex_7f.hex_0c.Thm_OAI_UniversalTensorSquare_sg20719

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,11,9,8,7,4,2,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,3,3,3,2,1,1,1,1,1,1,1,1,1] [8,7,5,4,4,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg14576
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20719

end UniversalTensorSquare
end
end OAI
