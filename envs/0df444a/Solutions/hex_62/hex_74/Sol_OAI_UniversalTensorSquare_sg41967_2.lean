-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41967
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:32:26.566211+00:00
-- url     : https://prove2.me/submissions/98f890e8-11c2-4c60-a7f5-33904d4a2126

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3a.hex_e4.Thm_OAI_UniversalTensorSquare_sg271
import Theorems.hex_80.hex_1f.Thm_OAI_UniversalTensorSquare_sg18909
import Theorems.hex_7d.hex_63.Thm_OAI_UniversalTensorSquare_sg11230

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,9,8,4,4,3,2,2,2,2,2,1] := by
  have h12 : RowSquare [10,8,5,4,3,2,1,1,1,1,1,1,1] [5,5,5,5,3,3,2,2,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg271 _root_.OAI.UniversalTensorSquare.sg18909
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11230

end UniversalTensorSquare
end
end OAI
