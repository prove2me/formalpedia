-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25649
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:26.913608+00:00
-- url     : https://prove2.me/submissions/7e766a9d-e939-4f8b-9f57-f4a16ac1de45

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7a.hex_05.Thm_OAI_UniversalTensorSquare_sg8429
import Theorems.hex_6b.hex_e1.Thm_OAI_UniversalTensorSquare_sg10260

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,6,6,4,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8429 _root_.OAI.UniversalTensorSquare.sg10260

end UniversalTensorSquare
end
end OAI
