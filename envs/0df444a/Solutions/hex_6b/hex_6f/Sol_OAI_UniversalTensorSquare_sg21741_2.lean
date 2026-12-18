-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21741
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:50.765273+00:00
-- url     : https://prove2.me/submissions/5b7baae2-ab4e-4c63-9407-af935f58e60f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_48.Thm_OAI_UniversalTensorSquare_sg6310
import Theorems.hex_8d.hex_40.Thm_OAI_UniversalTensorSquare_sg7328

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,6,6,5,5,5,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6310 _root_.OAI.UniversalTensorSquare.sg7328

end UniversalTensorSquare
end
end OAI
