-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24371
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:25.060995+00:00
-- url     : https://prove2.me/submissions/c3a55830-e3c7-4256-92c6-ec18f474dd4f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_39.hex_40.Thm_OAI_UniversalTensorSquare_sg8535
import Theorems.hex_53.hex_07.Thm_OAI_UniversalTensorSquare_sg10098

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,6,5,5,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8535 _root_.OAI.UniversalTensorSquare.sg10098

end UniversalTensorSquare
end
end OAI
