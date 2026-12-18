-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31186
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:50:00.367282+00:00
-- url     : https://prove2.me/submissions/f47a8b2e-6cbe-40f2-b07f-25262826cd58

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_ec.Thm_OAI_UniversalTensorSquare_sg143
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_75.hex_9b.Thm_OAI_UniversalTensorSquare_sg21134

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,10,4,3,3,2,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,3,1,1] [3,3,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg143 _root_.OAI.UniversalTensorSquare.sg4
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21134

end UniversalTensorSquare
end
end OAI
