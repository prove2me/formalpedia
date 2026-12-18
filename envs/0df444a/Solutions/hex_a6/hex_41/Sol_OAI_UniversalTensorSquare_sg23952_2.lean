-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23952
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:26:22.632575+00:00
-- url     : https://prove2.me/submissions/8085227b-1f68-47cf-a6b0-5f94c3d5e656

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_7b.Thm_OAI_UniversalTensorSquare_sg8665
import Theorems.hex_e3.hex_da.Thm_OAI_UniversalTensorSquare_sg9748

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,6,5,5,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8665 _root_.OAI.UniversalTensorSquare.sg9748

end UniversalTensorSquare
end
end OAI
