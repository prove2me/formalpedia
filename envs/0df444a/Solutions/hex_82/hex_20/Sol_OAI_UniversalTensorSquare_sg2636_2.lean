-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2636
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:19:50.289722+00:00
-- url     : https://prove2.me/submissions/3540109d-209f-461c-98e6-663843d4030a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2e.hex_c7.Thm_OAI_UniversalTensorSquare_sg241
import Theorems.hex_01.hex_f8.Thm_OAI_UniversalTensorSquare_sg91

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,3,2,1,1,1] [3,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg241 _root_.OAI.UniversalTensorSquare.sg91

end UniversalTensorSquare
end
end OAI
