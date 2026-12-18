-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24201
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:02.172989+00:00
-- url     : https://prove2.me/submissions/e450b3d6-8d16-409b-ae88-0f873c10735e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ea.hex_b2.Thm_OAI_UniversalTensorSquare_sg8430
import Theorems.hex_96.hex_d6.Thm_OAI_UniversalTensorSquare_sg10220

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,6,6,6,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8430 _root_.OAI.UniversalTensorSquare.sg10220

end UniversalTensorSquare
end
end OAI
