-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28043
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:16.103281+00:00
-- url     : https://prove2.me/submissions/8177bba8-31d2-4e14-a669-5608addce804

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_c4.hex_e7.Thm_OAI_UniversalTensorSquare_sg287
import Theorems.hex_1f.hex_56.Thm_OAI_UniversalTensorSquare_sg21263

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,5,4,4,2,2,2,2,2,2,2,2,2,1,1] := by
  have h12 : RowSquare [4,2,2,1] [3,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg287
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21263

end UniversalTensorSquare
end
end OAI
