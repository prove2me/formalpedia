-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30301
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:05.10284+00:00
-- url     : https://prove2.me/submissions/6efcaa3b-c487-4a58-9945-8c65a955e7e8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_ba.Thm_OAI_UniversalTensorSquare_sg8
import Theorems.hex_ad.hex_a0.Thm_OAI_UniversalTensorSquare_sg8221
import Theorems.hex_fe.hex_d5.Thm_OAI_UniversalTensorSquare_sg5629

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,6,2,2,2,2,2,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [6,6,3,2,1,1,1,1,1,1,1,1] [8,3,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8 _root_.OAI.UniversalTensorSquare.sg8221
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5629

end UniversalTensorSquare
end
end OAI
