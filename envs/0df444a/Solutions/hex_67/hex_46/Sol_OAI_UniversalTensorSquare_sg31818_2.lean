-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31818
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:39.573846+00:00
-- url     : https://prove2.me/submissions/f3149561-89e9-4481-8c57-a9fee9ab04bc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_ec.hex_46.Thm_OAI_UniversalTensorSquare_sg15285

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [13,6,6,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [2,2,2,2,1,1,1,1,1,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg15285

end UniversalTensorSquare
end
end OAI
