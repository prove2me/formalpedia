-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24742
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:58.392784+00:00
-- url     : https://prove2.me/submissions/11998826-173a-433a-8ec4-79e9e74adcf0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_97.hex_53.Thm_OAI_UniversalTensorSquare_sg8365
import Theorems.hex_ea.hex_bc.Thm_OAI_UniversalTensorSquare_sg10664

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,6,6,4,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8365 _root_.OAI.UniversalTensorSquare.sg10664

end UniversalTensorSquare
end
end OAI
