-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34316
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:10:12.367537+00:00
-- url     : https://prove2.me/submissions/79610e66-ea1c-4fa9-9e28-9e7962db6b56

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_5c.Thm_OAI_UniversalTensorSquare_sg20511
import Theorems.hex_1d.hex_be.Thm_OAI_UniversalTensorSquare_sg17312

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,9,5,3,3,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20511 _root_.OAI.UniversalTensorSquare.sg17312

end UniversalTensorSquare
end
end OAI
