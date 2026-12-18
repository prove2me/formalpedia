-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24210
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:02.500626+00:00
-- url     : https://prove2.me/submissions/e05c7f1e-c0a6-497f-89e6-2721218e686c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_17.hex_fd.Thm_OAI_UniversalTensorSquare_sg334
import Theorems.hex_e8.hex_c2.Thm_OAI_UniversalTensorSquare_sg21326

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,6,6,6,4,4,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg334 _root_.OAI.UniversalTensorSquare.sg21326

end UniversalTensorSquare
end
end OAI
