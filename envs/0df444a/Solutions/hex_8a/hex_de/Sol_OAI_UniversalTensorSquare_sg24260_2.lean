-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24260
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:23.733179+00:00
-- url     : https://prove2.me/submissions/3f3d21ff-4e8f-4f70-b4cf-9b9e798c6fef

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_eb.hex_07.Thm_OAI_UniversalTensorSquare_sg8465
import Theorems.hex_55.hex_02.Thm_OAI_UniversalTensorSquare_sg10180

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,5,4,4,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8465 _root_.OAI.UniversalTensorSquare.sg10180

end UniversalTensorSquare
end
end OAI
