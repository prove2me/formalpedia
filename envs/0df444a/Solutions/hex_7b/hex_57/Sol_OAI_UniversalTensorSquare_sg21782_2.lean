-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21782
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:44.075717+00:00
-- url     : https://prove2.me/submissions/c4811831-52b7-4644-af58-08de95c3ae2f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_18.hex_d9.Thm_OAI_UniversalTensorSquare_sg3913
import Theorems.hex_ae.hex_9d.Thm_OAI_UniversalTensorSquare_sg6800

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,5,5,4,3,3,3,1] := by
  have h12 : RowSquare [6,5,2,1,1,1,1,1,1] [4,4,4,2,2,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg3913
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6800

end UniversalTensorSquare
end
end OAI
