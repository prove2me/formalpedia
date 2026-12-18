-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg14132
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:36.981898+00:00
-- url     : https://prove2.me/submissions/298eaa17-3217-4a03-bffe-e8e9c969e7f5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7e.hex_61.Thm_OAI_UniversalTensorSquare_sg2959
import Theorems.hex_93.hex_a7.Thm_OAI_UniversalTensorSquare_sg2297

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,2,2,1,1,1,1,1,1,1,1,1] [6,6,5,5,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2959 _root_.OAI.UniversalTensorSquare.sg2297

end UniversalTensorSquare
end
end OAI
