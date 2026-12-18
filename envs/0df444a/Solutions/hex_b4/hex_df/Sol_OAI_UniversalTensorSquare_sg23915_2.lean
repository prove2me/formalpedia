-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23915
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:26:00.140017+00:00
-- url     : https://prove2.me/submissions/80788dec-7f4a-4c2e-a931-8a12c69727f5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_0f.Thm_OAI_UniversalTensorSquare_sg8484
import Theorems.hex_1e.hex_b6.Thm_OAI_UniversalTensorSquare_sg10316

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,6,4,3,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8484 _root_.OAI.UniversalTensorSquare.sg10316

end UniversalTensorSquare
end
end OAI
