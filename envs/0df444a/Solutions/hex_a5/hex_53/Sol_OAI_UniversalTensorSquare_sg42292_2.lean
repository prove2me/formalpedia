-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42292
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:10.72247+00:00
-- url     : https://prove2.me/submissions/aefd6358-5263-44e1-a55f-80ca72fa4dd7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_04.hex_ae.Thm_OAI_UniversalTensorSquare_sg14467
import Theorems.hex_37.hex_51.Thm_OAI_UniversalTensorSquare_sg771
import Theorems.hex_c6.hex_1e.Thm_OAI_UniversalTensorSquare_sg12544

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,11,8,7,7,3,3,3,2,1,1,1,1,1] := by
  have h12 : RowSquare [10,9,4,3,2,2,1,1,1,1,1,1,1] [7,6,4,4,4,2,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14467 _root_.OAI.UniversalTensorSquare.sg771
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg12544

end UniversalTensorSquare
end
end OAI
