-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg727
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:19.622363+00:00
-- url     : https://prove2.me/submissions/610e18dd-3e3b-4777-a28b-6db4186a2997

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d8.hex_16.Thm_OAI_UniversalTensorSquare_sg42
import Theorems.hex_14.hex_3a.Thm_OAI_UniversalTensorSquare_sg46

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2,2,2,1,1,1,1] [6,4] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg42 _root_.OAI.UniversalTensorSquare.sg46

end UniversalTensorSquare
end
end OAI
