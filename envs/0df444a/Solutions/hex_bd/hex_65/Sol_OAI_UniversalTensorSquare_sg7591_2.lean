-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7591
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:42:22.196147+00:00
-- url     : https://prove2.me/submissions/882fe92f-43ca-49a6-88b6-d48d6a11283b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_72.hex_22.Thm_OAI_UniversalTensorSquare_sg590
import Theorems.hex_18.hex_0e.Thm_OAI_UniversalTensorSquare_sg1340

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [5,5,4,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg590 _root_.OAI.UniversalTensorSquare.sg1340

end UniversalTensorSquare
end
end OAI
