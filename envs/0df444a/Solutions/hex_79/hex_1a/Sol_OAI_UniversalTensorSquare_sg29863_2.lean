-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29863
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:39.764087+00:00
-- url     : https://prove2.me/submissions/3d01cee4-a3ed-4f86-85a5-c7326a092fa3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_12.hex_19.Thm_OAI_UniversalTensorSquare_sg8446
import Theorems.hex_a4.hex_83.Thm_OAI_UniversalTensorSquare_sg10392

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,7,5,3,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8446 _root_.OAI.UniversalTensorSquare.sg10392

end UniversalTensorSquare
end
end OAI
