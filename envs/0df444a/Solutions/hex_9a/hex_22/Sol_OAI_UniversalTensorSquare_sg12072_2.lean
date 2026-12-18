-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12072
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:07.802133+00:00
-- url     : https://prove2.me/submissions/1629d5e2-f933-4ef7-884e-39363a36859a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_15.hex_65.Thm_OAI_UniversalTensorSquare_sg112
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_2c.hex_a3.Thm_OAI_UniversalTensorSquare_sg2555

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [7,3,3,2,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [4,2,1,1,1,1] [7,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg112 _root_.OAI.UniversalTensorSquare.sg4
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2555

end UniversalTensorSquare
end
end OAI
