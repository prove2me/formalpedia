-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38545
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:25.075728+00:00
-- url     : https://prove2.me/submissions/8955074b-1fef-40e3-86b9-a7a2a127c5da

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_00.hex_95.Thm_OAI_UniversalTensorSquare_sg165
import Theorems.hex_8b.hex_92.Thm_OAI_UniversalTensorSquare_sg15610
import Theorems.hex_11.hex_fd.Thm_OAI_UniversalTensorSquare_sg12578

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,7,6,6,2,2,2,2,2,1,1] := by
  have h12 : RowSquare [10,9,4,3,2,2,1,1,1,1,1,1,1] [6,5,4,4,4,4,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg165 _root_.OAI.UniversalTensorSquare.sg15610
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg12578

end UniversalTensorSquare
end
end OAI
