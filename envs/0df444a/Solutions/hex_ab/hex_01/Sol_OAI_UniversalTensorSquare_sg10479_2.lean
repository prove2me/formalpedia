-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10479
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:49:06.054155+00:00
-- url     : https://prove2.me/submissions/c1cb19b7-9a38-4ce8-ad70-366075031cf2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_0f.hex_bf.Thm_OAI_UniversalTensorSquare_sg7000

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [8,6,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg7000

end UniversalTensorSquare
end
end OAI
