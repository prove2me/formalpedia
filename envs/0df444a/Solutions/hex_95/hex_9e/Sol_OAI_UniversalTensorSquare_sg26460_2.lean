-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26460
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:39:31.1244+00:00
-- url     : https://prove2.me/submissions/cb2a2d76-3e22-4c8c-9c76-8e535988a444

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_90.hex_c0.Thm_OAI_UniversalTensorSquare_sg25
import Theorems.hex_ba.hex_b1.Thm_OAI_UniversalTensorSquare_sg5439
import Theorems.hex_65.hex_e0.Thm_OAI_UniversalTensorSquare_sg6906

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,5,5,2,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [10,3,3,3,3,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg25 _root_.OAI.UniversalTensorSquare.sg5439
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6906

end UniversalTensorSquare
end
end OAI
