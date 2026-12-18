-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40612
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:33:19.642183+00:00
-- url     : https://prove2.me/submissions/4a89368f-87d4-4863-89af-8fd5d0c77f64

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_b2.hex_aa.Thm_OAI_UniversalTensorSquare_sg14625
import Theorems.hex_8e.hex_a9.Thm_OAI_UniversalTensorSquare_sg20640

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,7,7,4,3,3,3,2,2,1,1] := by
  have h12 : RowSquare [6,5,4,3,2,2,1,1,1,1,1,1,1,1,1] [8,7,6,3,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg14625
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20640

end UniversalTensorSquare
end
end OAI
