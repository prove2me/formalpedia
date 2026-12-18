-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg19640
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:38.579011+00:00
-- url     : https://prove2.me/submissions/a41a73b8-e29c-407b-81d1-bdb1143811cc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_5b.hex_78.Thm_OAI_UniversalTensorSquare_sg13506

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [7,7,6,5,5,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [3,2] [2,2,1] 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg13506

end UniversalTensorSquare
end
end OAI
