-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26812
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:22.229739+00:00
-- url     : https://prove2.me/submissions/dd36a4e3-375c-41e0-b450-cb94b737477f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_61.hex_c9.Thm_OAI_UniversalTensorSquare_sg4622
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_5a.hex_e8.Thm_OAI_UniversalTensorSquare_sg11278

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,3,3,3,3,3,2,1] := by
  have h12 : RowSquare [6,4,2,2,1,1,1,1,1,1] [6,5,4,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4622 _root_.OAI.UniversalTensorSquare.sg5
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11278

end UniversalTensorSquare
end
end OAI
