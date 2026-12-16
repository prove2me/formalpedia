-- Prove2me | solution 3 for OAI.UniversalTensorSquare.sg451
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:15.623413+00:00
-- url     : https://prove2.me/submissions/a81ef51a-0773-41cd-b023-382a7e435eb4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f5.hex_af.Thm_OAI_UniversalTensorSquare_sg7
import Theorems.hex_b4.hex_5b.Thm_OAI_UniversalTensorSquare_sg92

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,1,1,1,1,1,1] [6,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7 _root_.OAI.UniversalTensorSquare.sg92

end UniversalTensorSquare
end
end OAI
