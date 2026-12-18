-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7712
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:03.452712+00:00
-- url     : https://prove2.me/submissions/b8c5aee7-b033-40c3-a1b1-a536f2ceac1f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_71.hex_03.Thm_OAI_UniversalTensorSquare_sg588
import Theorems.hex_14.hex_bf.Thm_OAI_UniversalTensorSquare_sg1358

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [7,7,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg588 _root_.OAI.UniversalTensorSquare.sg1358

end UniversalTensorSquare
end
end OAI
