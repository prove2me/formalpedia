-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8427
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:49:45.841781+00:00
-- url     : https://prove2.me/submissions/52e021b1-be0c-4329-85fd-3cd9f3f7ae93

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_6a.Thm_OAI_UniversalTensorSquare_sg849
import Theorems.hex_81.hex_23.Thm_OAI_UniversalTensorSquare_sg1331

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,3,2,1,1,1,1,1,1] [3,3,3,3,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg849 _root_.OAI.UniversalTensorSquare.sg1331

end UniversalTensorSquare
end
end OAI
