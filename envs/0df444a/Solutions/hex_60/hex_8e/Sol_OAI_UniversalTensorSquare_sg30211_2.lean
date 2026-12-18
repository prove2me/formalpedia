-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30211
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:16.392695+00:00
-- url     : https://prove2.me/submissions/4492531b-9615-4501-8970-0780d373037b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_c9.Thm_OAI_UniversalTensorSquare_sg8438
import Theorems.hex_ea.hex_dd.Thm_OAI_UniversalTensorSquare_sg10292

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,5,4,4,3,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8438 _root_.OAI.UniversalTensorSquare.sg10292

end UniversalTensorSquare
end
end OAI
