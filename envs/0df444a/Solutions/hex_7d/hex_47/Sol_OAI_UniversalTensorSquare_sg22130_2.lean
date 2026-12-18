-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22130
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:48:52.35917+00:00
-- url     : https://prove2.me/submissions/e0d7d827-8bd1-4ab5-bc81-950a52cb3262

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_8e.hex_db.Thm_OAI_UniversalTensorSquare_sg3964
import Theorems.hex_6a.hex_9b.Thm_OAI_UniversalTensorSquare_sg6779

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,6,6,4,4,4,3,2,1] := by
  have h12 : RowSquare [6,5,2,1,1,1,1,1,1] [5,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg3964
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6779

end UniversalTensorSquare
end
end OAI
