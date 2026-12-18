-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30855
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:46:13.493516+00:00
-- url     : https://prove2.me/submissions/d75e8e9f-cb42-4b11-9723-91234a17303d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_67.hex_34.Thm_OAI_UniversalTensorSquare_sg7781
import Theorems.hex_55.hex_aa.Thm_OAI_UniversalTensorSquare_sg9295

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,4,4,4,4,3,2,1,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [4,3,2,2,2,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg7781
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9295

end UniversalTensorSquare
end
end OAI
