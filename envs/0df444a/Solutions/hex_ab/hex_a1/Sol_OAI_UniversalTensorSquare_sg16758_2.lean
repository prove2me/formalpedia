-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg16758
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:12.578765+00:00
-- url     : https://prove2.me/submissions/ac091f9e-af94-4c5a-a8b8-1440859ceb0e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c7.hex_6e.Thm_OAI_UniversalTensorSquare_sg3687
import Theorems.hex_d3.hex_9e.Thm_OAI_UniversalTensorSquare_sg4083

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,4,3,2,2,1,1,1,1,1,1,1,1,1] [7,7,6,6,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3687 _root_.OAI.UniversalTensorSquare.sg4083

end UniversalTensorSquare
end
end OAI
