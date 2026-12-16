-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2626
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:19:50.289554+00:00
-- url     : https://prove2.me/submissions/5e00027d-d878-4c31-9a61-8b6b358e95ee

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_cd.hex_e7.Thm_OAI_UniversalTensorSquare_sg474
import Theorems.hex_68.hex_98.Thm_OAI_UniversalTensorSquare_sg38

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,3,2,1,1,1] [1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg474 _root_.OAI.UniversalTensorSquare.sg38

end UniversalTensorSquare
end
end OAI
