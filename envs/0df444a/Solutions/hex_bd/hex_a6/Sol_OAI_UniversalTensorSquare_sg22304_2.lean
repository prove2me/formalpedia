-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22304
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:48:08.305485+00:00
-- url     : https://prove2.me/submissions/162aca72-7d9c-4640-9fa3-48224c1463b6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_db.Thm_OAI_UniversalTensorSquare_sg3964
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_02.hex_98.Thm_OAI_UniversalTensorSquare_sg6670

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,8,7,6,2,2,2,1,1,1] := by
  have h12 : RowSquare [7,5,1,1,1,1,1,1,1] [5,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3964 _root_.OAI.UniversalTensorSquare.sg6
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6670

end UniversalTensorSquare
end
end OAI
