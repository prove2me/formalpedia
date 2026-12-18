-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9170
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:52:21.075854+00:00
-- url     : https://prove2.me/submissions/51bd9753-b2f8-43df-9033-1ad937eff0e3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0f.hex_8d.Thm_OAI_UniversalTensorSquare_sg2296
import Theorems.hex_a5.hex_76.Thm_OAI_UniversalTensorSquare_sg586

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [4,4,4,3,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2296 _root_.OAI.UniversalTensorSquare.sg586

end UniversalTensorSquare
end
end OAI
