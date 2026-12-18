-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28359
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:22.546101+00:00
-- url     : https://prove2.me/submissions/9eb93742-183f-4724-b2cb-88a24f99038b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8648
import Theorems.hex_74.hex_11.Thm_OAI_UniversalTensorSquare_sg9890

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,5,5,5,4,4,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8648 _root_.OAI.UniversalTensorSquare.sg9890

end UniversalTensorSquare
end
end OAI
