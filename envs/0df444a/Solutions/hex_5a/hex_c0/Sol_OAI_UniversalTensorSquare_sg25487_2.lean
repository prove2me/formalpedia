-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25487
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:36.394487+00:00
-- url     : https://prove2.me/submissions/9b8694b6-ced1-49ae-845c-d7cf688894f1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_06.hex_05.Thm_OAI_UniversalTensorSquare_sg5024
import Theorems.hex_af.hex_a5.Thm_OAI_UniversalTensorSquare_sg6398

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,5,5,4,4,3,3,3,1] := by
  have h12 : RowSquare [6,5,3,2,1,1,1,1,1,1,1,1] [7,6,6,3,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg5024
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6398

end UniversalTensorSquare
end
end OAI
