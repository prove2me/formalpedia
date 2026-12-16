-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6276
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:26:45.110324+00:00
-- url     : https://prove2.me/submissions/e6911786-e203-4028-86d9-fdbbad373775

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d9.hex_dd.Thm_OAI_UniversalTensorSquare_sg602
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1] [6,6,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg602 _root_.OAI.UniversalTensorSquare.sg998

end UniversalTensorSquare
end
end OAI
