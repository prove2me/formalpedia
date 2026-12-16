-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6735
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:32:53.945173+00:00
-- url     : https://prove2.me/submissions/3ac796d0-a646-4ff3-98f8-0ea75db291c3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a9.hex_8d.Thm_OAI_UniversalTensorSquare_sg1523
import Theorems.hex_a5.hex_76.Thm_OAI_UniversalTensorSquare_sg586

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,1,1,1,1,1,1,1,1,1] [4,4,4,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1523 _root_.OAI.UniversalTensorSquare.sg586

end UniversalTensorSquare
end
end OAI
