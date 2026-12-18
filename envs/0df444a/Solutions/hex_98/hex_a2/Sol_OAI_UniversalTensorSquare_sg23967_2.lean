-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23967
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:43:45.569775+00:00
-- url     : https://prove2.me/submissions/a402305c-5ef1-438f-be89-1d3f65348dff

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_53.hex_07.Thm_OAI_UniversalTensorSquare_sg10098
import Theorems.hex_de.hex_6c.Thm_OAI_UniversalTensorSquare_sg6943

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,6,6,4,2,2,2,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [5,4,4,4,3,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg10098
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6943

end UniversalTensorSquare
end
end OAI
