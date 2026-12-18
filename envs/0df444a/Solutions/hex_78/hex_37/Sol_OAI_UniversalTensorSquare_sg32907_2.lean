-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32907
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:20.662406+00:00
-- url     : https://prove2.me/submissions/7827de1f-eaf0-4f30-88ff-e938326800a1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_02.hex_6a.Thm_OAI_UniversalTensorSquare_sg14647
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_7b.hex_a0.Thm_OAI_UniversalTensorSquare_sg20423

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,9,8,8,4,3,3,2,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,3,2,2,1,1,1,1,1,1,1,1,1] [7,6,5,5,5,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14647 _root_.OAI.UniversalTensorSquare.sg5
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20423

end UniversalTensorSquare
end
end OAI
