-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34521
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:35.807366+00:00
-- url     : https://prove2.me/submissions/abcebeee-6af4-4908-9832-9289880ee923

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a9.hex_cb.Thm_OAI_UniversalTensorSquare_sg31942
import Theorems.hex_3a.hex_e4.Thm_OAI_UniversalTensorSquare_sg271
import Theorems.hex_26.hex_bd.Thm_OAI_UniversalTensorSquare_sg767

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,10,5,5,2,2,2,2,1,1] := by
  have h12 : RowSquare [12,10,5,4,3,2,2,2,2,2,2,2,2,1,1] [8,8,8,8,5,5,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg31942 _root_.OAI.UniversalTensorSquare.sg271
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg767

end UniversalTensorSquare
end
end OAI
