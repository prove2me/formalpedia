-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31424
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:53.284098+00:00
-- url     : https://prove2.me/submissions/dc6eaa67-31b0-4ae8-b8c6-faa6ec46744f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8648
import Theorems.hex_ad.hex_c9.Thm_OAI_UniversalTensorSquare_sg9995

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,10,6,6,5,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8648 _root_.OAI.UniversalTensorSquare.sg9995

end UniversalTensorSquare
end
end OAI
