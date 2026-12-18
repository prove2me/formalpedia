-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10498
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:51.97448+00:00
-- url     : https://prove2.me/submissions/7a5effe2-fc60-4d01-9781-1bac1ede1345

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_66.hex_51.Thm_OAI_UniversalTensorSquare_sg1338
import Theorems.hex_14.hex_bf.Thm_OAI_UniversalTensorSquare_sg1358

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [8,8,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1338 _root_.OAI.UniversalTensorSquare.sg1358

end UniversalTensorSquare
end
end OAI
