-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22061
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:50.111311+00:00
-- url     : https://prove2.me/submissions/63b818ed-a5f9-4557-8277-d1a5a3bc5090

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_18.hex_d9.Thm_OAI_UniversalTensorSquare_sg3913
import Theorems.hex_17.hex_77.Thm_OAI_UniversalTensorSquare_sg6768

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,8,5,3,3,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,1,1,1,1,1,1] [6,3,3,2,2,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg3913
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6768

end UniversalTensorSquare
end
end OAI
