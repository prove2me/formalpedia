-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4797
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:54.129155+00:00
-- url     : https://prove2.me/submissions/4f9db06e-51f7-45dc-ba6d-20e67829fd6b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a8.hex_97.Thm_OAI_UniversalTensorSquare_sg2596
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,2,2,1,1] [4,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2596 _root_.OAI.UniversalTensorSquare.sg6

end UniversalTensorSquare
end
end OAI
