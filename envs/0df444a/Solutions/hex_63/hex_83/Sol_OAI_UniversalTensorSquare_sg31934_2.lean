-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31934
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:39.537775+00:00
-- url     : https://prove2.me/submissions/d90e17ac-03b1-4e2e-b62b-d71cb6015d39

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_d1.hex_20.Thm_OAI_UniversalTensorSquare_sg18274

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [22,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [5,4,2,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg18274

end UniversalTensorSquare
end
end OAI
