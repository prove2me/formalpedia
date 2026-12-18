-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12138
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:17.89384+00:00
-- url     : https://prove2.me/submissions/0cd4005b-1b54-4ff7-9b2f-6e044d08374f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_f4.hex_16.Thm_OAI_UniversalTensorSquare_sg459
import Theorems.hex_d2.hex_b4.Thm_OAI_UniversalTensorSquare_sg2548

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [7,5,3,3,3,2,1] := by
  have h12 : RowSquare [4,2,1,1,1,1] [4,3,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg459
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2548

end UniversalTensorSquare
end
end OAI
