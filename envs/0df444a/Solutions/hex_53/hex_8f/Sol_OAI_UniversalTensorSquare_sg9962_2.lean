-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9962
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:39.014684+00:00
-- url     : https://prove2.me/submissions/d356c5e4-6b40-4d13-906b-aa56170b40f3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_45.Thm_OAI_UniversalTensorSquare_sg525
import Theorems.hex_ff.hex_72.Thm_OAI_UniversalTensorSquare_sg2371

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [7,6,4,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg525 _root_.OAI.UniversalTensorSquare.sg2371

end UniversalTensorSquare
end
end OAI
