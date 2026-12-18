-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7247
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:34.492128+00:00
-- url     : https://prove2.me/submissions/7a476414-54cd-44df-8064-b26aaa2fa3cc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2f.hex_33.Thm_OAI_UniversalTensorSquare_sg915

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1] [4,4,4,4,4] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg915 _root_.OAI.UniversalTensorSquare.sg915

end UniversalTensorSquare
end
end OAI
