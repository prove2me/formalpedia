-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28815
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:36.740713+00:00
-- url     : https://prove2.me/submissions/a17271c9-c3f6-41a4-99bc-03d9caacb6f9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_54.Thm_OAI_UniversalTensorSquare_sg8434
import Theorems.hex_6d.hex_bc.Thm_OAI_UniversalTensorSquare_sg10272

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,5,5,4,4,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8434 _root_.OAI.UniversalTensorSquare.sg10272

end UniversalTensorSquare
end
end OAI
