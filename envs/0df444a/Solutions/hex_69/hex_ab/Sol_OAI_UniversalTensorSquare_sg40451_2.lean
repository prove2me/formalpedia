-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40451
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:51.505136+00:00
-- url     : https://prove2.me/submissions/40bbacbf-a341-4411-82af-b67f2a258562

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_cf.Thm_OAI_UniversalTensorSquare_sg20864
import Theorems.hex_fb.hex_c2.Thm_OAI_UniversalTensorSquare_sg15805

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,7,7,6,5,4,4,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20864 _root_.OAI.UniversalTensorSquare.sg15805

end UniversalTensorSquare
end
end OAI
