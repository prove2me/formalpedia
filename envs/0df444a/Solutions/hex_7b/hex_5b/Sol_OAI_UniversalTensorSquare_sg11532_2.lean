-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11532
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:03.885653+00:00
-- url     : https://prove2.me/submissions/9ad22b61-a661-4cfa-8f87-997fb09f1d50

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_49.hex_38.Thm_OAI_UniversalTensorSquare_sg2103

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,3,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [3,2,2,1,1,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg2103

end UniversalTensorSquare
end
end OAI
