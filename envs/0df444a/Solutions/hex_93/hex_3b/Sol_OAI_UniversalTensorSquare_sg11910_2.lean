-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11910
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:03.973018+00:00
-- url     : https://prove2.me/submissions/7c4945eb-1448-4a0c-a81e-111a74057af9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_0e.Thm_OAI_UniversalTensorSquare_sg248
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_33.hex_ee.Thm_OAI_UniversalTensorSquare_sg2048

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,4,2,2,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [10,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg248 _root_.OAI.UniversalTensorSquare.sg5
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2048

end UniversalTensorSquare
end
end OAI
