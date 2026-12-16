-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2277
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:46:38.848488+00:00
-- url     : https://prove2.me/submissions/4d1730cf-a904-4e57-a286-c7149519327d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_ee.hex_42.Thm_OAI_UniversalTensorSquare_sg892

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,2,1,1,1,1] [3,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg892

end UniversalTensorSquare
end
end OAI
