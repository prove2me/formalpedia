-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3004
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:19.003482+00:00
-- url     : https://prove2.me/submissions/14fb2ad3-0f1b-48ab-986d-cb2d1f295498

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_84.hex_d2.Thm_OAI_UniversalTensorSquare_sg371

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,2,1] [3,3,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg371

end UniversalTensorSquare
end
end OAI
