-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34444
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:33:18.289055+00:00
-- url     : https://prove2.me/submissions/16ef9441-a480-401e-ad9d-3068838c8bbd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_71.hex_d8.Thm_OAI_UniversalTensorSquare_sg14616
import Theorems.hex_dc.hex_1d.Thm_OAI_UniversalTensorSquare_sg20649

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,9,9,2,2,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,4,3,2,2,1,1,1,1,1,1,1,1,1] [6,6,6,5,5,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg14616
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20649

end UniversalTensorSquare
end
end OAI
