-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21180
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:32.129976+00:00
-- url     : https://prove2.me/submissions/7f0d9d31-31d2-4d44-aee6-e7775e72a865

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_97.hex_39.Thm_OAI_UniversalTensorSquare_sg217
import Theorems.hex_0a.hex_bb.Thm_OAI_UniversalTensorSquare_sg12948

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,2,2,2,1,1] [9,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg217 _root_.OAI.UniversalTensorSquare.sg12948

end UniversalTensorSquare
end
end OAI
