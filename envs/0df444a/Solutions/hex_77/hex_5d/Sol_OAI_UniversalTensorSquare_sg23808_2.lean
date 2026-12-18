-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23808
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:58.040873+00:00
-- url     : https://prove2.me/submissions/8299c731-e29e-400b-a1b1-d24f30d15dc0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_d7.hex_b2.Thm_OAI_UniversalTensorSquare_sg5423
import Theorems.hex_07.hex_95.Thm_OAI_UniversalTensorSquare_sg9290

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,5,5,4,4,4,3,3,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [4,4,4,3,3,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5423
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9290

end UniversalTensorSquare
end
end OAI
