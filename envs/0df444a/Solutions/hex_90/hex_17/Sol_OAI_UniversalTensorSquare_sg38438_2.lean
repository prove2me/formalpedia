-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38438
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:40.9049+00:00
-- url     : https://prove2.me/submissions/a0ea4f7d-06c2-4d57-9fdd-a0d75406dad8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_f2.Thm_OAI_UniversalTensorSquare_sg18914
import Theorems.hex_7a.hex_f0.Thm_OAI_UniversalTensorSquare_sg20165

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,6,6,5,2,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18914 _root_.OAI.UniversalTensorSquare.sg20165

end UniversalTensorSquare
end
end OAI
