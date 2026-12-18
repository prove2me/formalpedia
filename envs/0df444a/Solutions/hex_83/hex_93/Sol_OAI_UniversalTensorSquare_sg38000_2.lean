-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:19.207585+00:00
-- url     : https://prove2.me/submissions/93f04d60-8753-40ed-8ebb-c6e4cc44fca5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_8f.Thm_OAI_UniversalTensorSquare_sg15677
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_ac.hex_d9.Thm_OAI_UniversalTensorSquare_sg14566

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,6,5,5,4,4,3,2,2,1] := by
  have h12 : RowSquare [11,9,3,2,1,1,1,1,1,1,1,1,1] [6,6,4,4,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15677 _root_.OAI.UniversalTensorSquare.sg10
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14566

end UniversalTensorSquare
end
end OAI
