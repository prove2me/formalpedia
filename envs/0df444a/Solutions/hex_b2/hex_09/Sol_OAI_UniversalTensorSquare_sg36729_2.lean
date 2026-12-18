-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36729
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:14:24.38574+00:00
-- url     : https://prove2.me/submissions/52c0da45-4d6a-4d7e-b260-28eefb5a06d6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_47.hex_29.Thm_OAI_UniversalTensorSquare_sg20537
import Theorems.hex_8b.hex_2e.Thm_OAI_UniversalTensorSquare_sg17455

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,7,6,5,3,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20537 _root_.OAI.UniversalTensorSquare.sg17455

end UniversalTensorSquare
end
end OAI
