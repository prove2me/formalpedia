-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24066
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:41:07.078392+00:00
-- url     : https://prove2.me/submissions/442f1d2d-dae2-445d-a458-f7ff1fa3a250

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3b.hex_ea.Thm_OAI_UniversalTensorSquare_sg5236
import Theorems.hex_f4.hex_ff.Thm_OAI_UniversalTensorSquare_sg33
import Theorems.hex_4d.hex_37.Thm_OAI_UniversalTensorSquare_sg6919

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,5,5,5,5,4,3,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [5,4,4,3,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5236 _root_.OAI.UniversalTensorSquare.sg33
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6919

end UniversalTensorSquare
end
end OAI
