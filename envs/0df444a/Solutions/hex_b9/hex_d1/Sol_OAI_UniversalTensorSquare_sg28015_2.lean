-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28015
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:41.110636+00:00
-- url     : https://prove2.me/submissions/c1a6305a-886b-44de-bce6-c15852e11c47

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_f7.hex_de.Thm_OAI_UniversalTensorSquare_sg295
import Theorems.hex_63.hex_01.Thm_OAI_UniversalTensorSquare_sg21237

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,5,4,3,3,3,2,2,2,2,2,2,2,1] := by
  have h12 : RowSquare [4,3,1,1] [3,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg295
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21237

end UniversalTensorSquare
end
end OAI
