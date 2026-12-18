-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6948
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:50.891171+00:00
-- url     : https://prove2.me/submissions/4157e2ba-a3ae-4120-8308-18b6f0b2f779

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001
import Theorems.hex_e0.hex_43.Thm_OAI_UniversalTensorSquare_sg1006

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1] [5,5,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1001 _root_.OAI.UniversalTensorSquare.sg1006

end UniversalTensorSquare
end
end OAI
