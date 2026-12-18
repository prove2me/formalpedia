-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23254
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:09.323397+00:00
-- url     : https://prove2.me/submissions/b008e065-fad0-4f9b-a882-d83ab04aa472

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_92.hex_92.Thm_OAI_UniversalTensorSquare_sg67
import Theorems.hex_32.hex_b0.Thm_OAI_UniversalTensorSquare_sg19572

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,7,3,3,2,2,2,2,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,2,1,1] [4,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg67
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg19572

end UniversalTensorSquare
end
end OAI
