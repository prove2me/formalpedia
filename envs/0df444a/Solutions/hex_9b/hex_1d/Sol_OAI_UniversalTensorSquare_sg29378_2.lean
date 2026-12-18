-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29378
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:26.071731+00:00
-- url     : https://prove2.me/submissions/60c5e2bf-dadd-4444-b232-b7693c84d5ad

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_34.hex_ce.Thm_OAI_UniversalTensorSquare_sg8418
import Theorems.hex_00.hex_4c.Thm_OAI_UniversalTensorSquare_sg10366

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,5,3,3,3,3,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8418 _root_.OAI.UniversalTensorSquare.sg10366

end UniversalTensorSquare
end
end OAI
