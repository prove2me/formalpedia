-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9832
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:27.715699+00:00
-- url     : https://prove2.me/submissions/a59d1db9-94e3-4416-8c54-ffca2beca0b4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_ae.Thm_OAI_UniversalTensorSquare_sg1377
import Theorems.hex_19.hex_5b.Thm_OAI_UniversalTensorSquare_sg1337

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,5,4,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1377 _root_.OAI.UniversalTensorSquare.sg1337

end UniversalTensorSquare
end
end OAI
