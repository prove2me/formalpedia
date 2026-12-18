-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12034
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:16.563779+00:00
-- url     : https://prove2.me/submissions/5464f316-2cab-4109-b1cf-6ca6cea07fd1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_5e.hex_1c.Thm_OAI_UniversalTensorSquare_sg458
import Theorems.hex_e4.hex_0e.Thm_OAI_UniversalTensorSquare_sg2550

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,6,4,3,2,1,1,1] := by
  have h12 : RowSquare [4,2,1,1,1,1] [4,3,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg458
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2550

end UniversalTensorSquare
end
end OAI
