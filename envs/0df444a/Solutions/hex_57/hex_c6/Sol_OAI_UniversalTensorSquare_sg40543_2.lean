-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40543
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:11.580164+00:00
-- url     : https://prove2.me/submissions/e4b735fc-4e96-4826-ad58-d19646f5ec5f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_10.Thm_OAI_UniversalTensorSquare_sg20529
import Theorems.hex_68.hex_ee.Thm_OAI_UniversalTensorSquare_sg17548

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,6,6,5,4,4,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20529 _root_.OAI.UniversalTensorSquare.sg17548

end UniversalTensorSquare
end
end OAI
