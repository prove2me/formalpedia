-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23969
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:26:23.212475+00:00
-- url     : https://prove2.me/submissions/6e76d4a4-52ea-4bf8-ac08-fba2c28e4162

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_0f.Thm_OAI_UniversalTensorSquare_sg8484
import Theorems.hex_e9.hex_55.Thm_OAI_UniversalTensorSquare_sg10223

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,6,6,4,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8484 _root_.OAI.UniversalTensorSquare.sg10223

end UniversalTensorSquare
end
end OAI
