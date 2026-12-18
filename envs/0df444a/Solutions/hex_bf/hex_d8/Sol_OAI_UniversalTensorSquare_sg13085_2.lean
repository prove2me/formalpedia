-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13085
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:34.299909+00:00
-- url     : https://prove2.me/submissions/5589101e-596d-4fbb-9ac4-2fc07f65adc7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_05.Thm_OAI_UniversalTensorSquare_sg1637
import Theorems.hex_d2.hex_b4.Thm_OAI_UniversalTensorSquare_sg2548

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [7,5,3,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1637 _root_.OAI.UniversalTensorSquare.sg2548

end UniversalTensorSquare
end
end OAI
