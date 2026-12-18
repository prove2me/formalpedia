-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23019
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:13.509483+00:00
-- url     : https://prove2.me/submissions/cd925090-c045-434c-915a-7e42bcf8849f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d2.hex_02.Thm_OAI_UniversalTensorSquare_sg6157
import Theorems.hex_86.hex_4e.Thm_OAI_UniversalTensorSquare_sg7609

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,6,4,4,4,4,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6157 _root_.OAI.UniversalTensorSquare.sg7609

end UniversalTensorSquare
end
end OAI
