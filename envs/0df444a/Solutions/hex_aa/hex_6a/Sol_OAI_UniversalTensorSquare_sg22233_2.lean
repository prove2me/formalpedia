-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22233
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:48:52.682758+00:00
-- url     : https://prove2.me/submissions/8fdff52f-972d-4b6c-8a7b-aacad1027daa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_8e.hex_db.Thm_OAI_UniversalTensorSquare_sg3964
import Theorems.hex_83.hex_a9.Thm_OAI_UniversalTensorSquare_sg6798

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,7,7,6,3,3,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,1,1,1,1,1,1] [5,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg3964
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6798

end UniversalTensorSquare
end
end OAI
