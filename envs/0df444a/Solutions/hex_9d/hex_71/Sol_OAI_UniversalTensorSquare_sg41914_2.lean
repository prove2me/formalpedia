-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41914
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:10.772419+00:00
-- url     : https://prove2.me/submissions/81d4009f-951d-40c0-bb3b-4fc38ce6b2fc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_04.hex_ae.Thm_OAI_UniversalTensorSquare_sg14467
import Theorems.hex_26.hex_bd.Thm_OAI_UniversalTensorSquare_sg767
import Theorems.hex_9a.hex_f6.Thm_OAI_UniversalTensorSquare_sg12569

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,9,7,5,4,4,4,1,1,1,1,1,1] := by
  have h12 : RowSquare [10,9,4,3,2,2,1,1,1,1,1,1,1] [6,6,5,5,3,2,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14467 _root_.OAI.UniversalTensorSquare.sg767
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg12569

end UniversalTensorSquare
end
end OAI
