-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29520
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:35.576095+00:00
-- url     : https://prove2.me/submissions/aeea920d-2217-43a0-b9f0-9c0741a933a2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_12.hex_19.Thm_OAI_UniversalTensorSquare_sg8446
import Theorems.hex_22.hex_a9.Thm_OAI_UniversalTensorSquare_sg10379

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,5,5,5,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8446 _root_.OAI.UniversalTensorSquare.sg10379

end UniversalTensorSquare
end
end OAI
