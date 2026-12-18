-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37367
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:31:52.6229+00:00
-- url     : https://prove2.me/submissions/afd77e09-a716-47b1-a308-07bf8d9de34e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3a.hex_e4.Thm_OAI_UniversalTensorSquare_sg271
import Theorems.hex_30.hex_d6.Thm_OAI_UniversalTensorSquare_sg18913
import Theorems.hex_f5.hex_20.Thm_OAI_UniversalTensorSquare_sg11213

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,9,8,6,4,4,3,2,2,2,1] := by
  have h12 : RowSquare [10,8,5,4,3,2,1,1,1,1,1,1,1] [5,5,5,5,3,3,3,3,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg271 _root_.OAI.UniversalTensorSquare.sg18913
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11213

end UniversalTensorSquare
end
end OAI
