-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7403
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:41:37.65147+00:00
-- url     : https://prove2.me/submissions/ee49e151-edd4-44f4-8148-74e0d103407d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_d2.Thm_OAI_UniversalTensorSquare_sg895
import Theorems.hex_55.hex_00.Thm_OAI_UniversalTensorSquare_sg1039

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,1,1,1,1,1,1,1,1] [6,5,4,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg895 _root_.OAI.UniversalTensorSquare.sg1039

end UniversalTensorSquare
end
end OAI
