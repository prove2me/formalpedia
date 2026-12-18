-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8985
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:50:39.81036+00:00
-- url     : https://prove2.me/submissions/69b7f554-4283-4ef9-8d1b-5ec063b1e6ab

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a9.hex_08.Thm_OAI_UniversalTensorSquare_sg1891
import Theorems.hex_a1.hex_e7.Thm_OAI_UniversalTensorSquare_sg911

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,3,2,1,1,1,1,1,1,1,1] [4,3,3,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1891 _root_.OAI.UniversalTensorSquare.sg911

end UniversalTensorSquare
end
end OAI
