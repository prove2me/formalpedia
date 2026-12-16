-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3707
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:21:35.787666+00:00
-- url     : https://prove2.me/submissions/6bfa38a1-9b86-4f65-926e-a31a37872311

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bc.hex_b5.Thm_OAI_UniversalTensorSquare_sg180
import Theorems.hex_84.hex_d2.Thm_OAI_UniversalTensorSquare_sg371

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,2,2,2] [4,4,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg180 _root_.OAI.UniversalTensorSquare.sg371

end UniversalTensorSquare
end
end OAI
