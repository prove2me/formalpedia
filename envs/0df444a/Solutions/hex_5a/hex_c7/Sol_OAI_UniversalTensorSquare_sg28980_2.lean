-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28980
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:41.90988+00:00
-- url     : https://prove2.me/submissions/9cf65b99-d867-4277-86e8-03dde4e54869

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0d.hex_71.Thm_OAI_UniversalTensorSquare_sg15004
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_98.hex_ed.Thm_OAI_UniversalTensorSquare_sg877

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,6,5,2,2,2,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [8,6,3,2,2,2,2,2,2,2,1,1] [8,4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15004 _root_.OAI.UniversalTensorSquare.sg15
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg877

end UniversalTensorSquare
end
end OAI
