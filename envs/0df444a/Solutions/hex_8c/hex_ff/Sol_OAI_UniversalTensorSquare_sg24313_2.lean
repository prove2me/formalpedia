-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24313
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:39:06.06718+00:00
-- url     : https://prove2.me/submissions/b6c71c1e-ac00-40e2-a48c-f10a172d8edc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_90.hex_c0.Thm_OAI_UniversalTensorSquare_sg25
import Theorems.hex_9c.hex_4e.Thm_OAI_UniversalTensorSquare_sg5420
import Theorems.hex_d1.hex_62.Thm_OAI_UniversalTensorSquare_sg6937

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,6,3,3,3,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [8,3,3,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg25 _root_.OAI.UniversalTensorSquare.sg5420
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6937

end UniversalTensorSquare
end
end OAI
