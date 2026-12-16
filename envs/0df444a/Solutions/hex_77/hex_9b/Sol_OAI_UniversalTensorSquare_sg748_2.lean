-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg748
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:19.604251+00:00
-- url     : https://prove2.me/submissions/454d4dfb-3fdc-4863-a212-473d34f5010b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17
import Theorems.hex_b4.hex_5b.Thm_OAI_UniversalTensorSquare_sg92

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,2,1,1,1,1,1] [5,5] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg17 _root_.OAI.UniversalTensorSquare.sg92

end UniversalTensorSquare
end
end OAI
