-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32901
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:20.206127+00:00
-- url     : https://prove2.me/submissions/91f3531d-47c5-4622-9e6d-13a58b0ad692

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1b.hex_cc.Thm_OAI_UniversalTensorSquare_sg11748
import Theorems.hex_00.hex_95.Thm_OAI_UniversalTensorSquare_sg165
import Theorems.hex_00.hex_1c.Thm_OAI_UniversalTensorSquare_sg15769

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,9,8,8,4,2,2,2,2,2,1,1] := by
  have h12 : RowSquare [10,9,2,1,1,1,1,1,1,1,1,1,1] [4,3,3,3,3,3,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11748 _root_.OAI.UniversalTensorSquare.sg165
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg15769

end UniversalTensorSquare
end
end OAI
