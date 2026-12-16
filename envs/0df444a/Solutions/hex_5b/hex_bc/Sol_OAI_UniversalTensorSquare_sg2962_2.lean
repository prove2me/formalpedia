-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2962
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:17.26472+00:00
-- url     : https://prove2.me/submissions/be48e3eb-2697-4db9-95b9-efc901f64478

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,1,1,1] [3,3,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg1001

end UniversalTensorSquare
end
end OAI
