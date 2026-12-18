-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6389
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:02.654837+00:00
-- url     : https://prove2.me/submissions/7c39559b-70a9-435c-bd15-11a44805ebfe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_cf.hex_1a.Thm_OAI_UniversalTensorSquare_sg730

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,4,3,1,1] [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [4,2,2,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg730

end UniversalTensorSquare
end
end OAI
