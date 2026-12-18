-- Prove2me | solution 2 for OAI.UniversalTensorSquare.smallSupport13_33
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:21.287168+00:00
-- url     : https://prove2.me/submissions/a51b2567-90fe-41b3-a842-68780e3cb8f4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_7b.hex_42.Thm_OAI_UniversalTensorSquare_sg55

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,2] [9,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [2,2,2,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg55

end UniversalTensorSquare
end
end OAI
