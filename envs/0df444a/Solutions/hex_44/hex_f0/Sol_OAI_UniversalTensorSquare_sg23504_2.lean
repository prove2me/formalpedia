-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23504
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:29.330776+00:00
-- url     : https://prove2.me/submissions/25c7fc01-547d-48c4-909c-03723e6cd397

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f7.hex_de.Thm_OAI_UniversalTensorSquare_sg295
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_ed.hex_e0.Thm_OAI_UniversalTensorSquare_sg14409

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,9,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,4,2,1] [4,4,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg295 _root_.OAI.UniversalTensorSquare.sg10
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14409

end UniversalTensorSquare
end
end OAI
