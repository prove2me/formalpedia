-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22798
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:48:33.644641+00:00
-- url     : https://prove2.me/submissions/915ee8a2-80f0-4c31-81c1-98de72580566

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_6a.Thm_OAI_UniversalTensorSquare_sg849
import Theorems.hex_41.hex_37.Thm_OAI_UniversalTensorSquare_sg427
import Theorems.hex_70.hex_ff.Thm_OAI_UniversalTensorSquare_sg7653

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,5,5,4,2,2,2,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,4,3,2,1,1,1,1,1] [10,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg849 _root_.OAI.UniversalTensorSquare.sg427
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg7653

end UniversalTensorSquare
end
end OAI
