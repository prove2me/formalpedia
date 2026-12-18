-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18066
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:05.600425+00:00
-- url     : https://prove2.me/submissions/eba21f4f-25f3-418c-b0ea-1965b95d2d63

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_ef.Thm_OAI_UniversalTensorSquare_sg26
import Theorems.hex_06.hex_0b.Thm_OAI_UniversalTensorSquare_sg12825

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,4,3,2,1,1,1,1,1,1,1,1,1,1] [8,6,6,5,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg26 _root_.OAI.UniversalTensorSquare.sg12825

end UniversalTensorSquare
end
end OAI
