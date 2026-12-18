-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32963
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:20.294217+00:00
-- url     : https://prove2.me/submissions/c4d0c2a0-debc-4bc9-8e47-5ae89647f069

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1b.hex_cc.Thm_OAI_UniversalTensorSquare_sg11748
import Theorems.hex_00.hex_95.Thm_OAI_UniversalTensorSquare_sg165
import Theorems.hex_45.hex_9f.Thm_OAI_UniversalTensorSquare_sg15773

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,9,9,7,4,2,2,2,2,2,1,1] := by
  have h12 : RowSquare [10,9,2,1,1,1,1,1,1,1,1,1,1] [4,3,3,3,3,3,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11748 _root_.OAI.UniversalTensorSquare.sg165
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg15773

end UniversalTensorSquare
end
end OAI
