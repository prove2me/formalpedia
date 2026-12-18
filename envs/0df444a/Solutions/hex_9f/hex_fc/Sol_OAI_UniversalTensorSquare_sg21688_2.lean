-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21688
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:18.416118+00:00
-- url     : https://prove2.me/submissions/beeaadfc-7bc5-4e34-9240-493e7f0d41cf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_7a.hex_19.Thm_OAI_UniversalTensorSquare_sg3914
import Theorems.hex_37.hex_28.Thm_OAI_UniversalTensorSquare_sg6788

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,5,5,5,5,4,4,3] := by
  have h12 : RowSquare [6,5,2,1,1,1,1,1,1] [4,4,4,3,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg3914
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6788

end UniversalTensorSquare
end
end OAI
