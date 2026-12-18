-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30492
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:40.16791+00:00
-- url     : https://prove2.me/submissions/ecac53c9-e80a-4553-a0aa-5217dd8fc179

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6d.hex_5a.Thm_OAI_UniversalTensorSquare_sg8666
import Theorems.hex_b5.hex_3d.Thm_OAI_UniversalTensorSquare_sg9788

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,7,3,3,3,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8666 _root_.OAI.UniversalTensorSquare.sg9788

end UniversalTensorSquare
end
end OAI
