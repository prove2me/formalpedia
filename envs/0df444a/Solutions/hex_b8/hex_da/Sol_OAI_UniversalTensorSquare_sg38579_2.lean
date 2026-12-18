-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38579
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:56.431563+00:00
-- url     : https://prove2.me/submissions/6bbaca1d-8659-4001-aeca-63d8ca7e5b1d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_f2.Thm_OAI_UniversalTensorSquare_sg18914
import Theorems.hex_1c.hex_51.Thm_OAI_UniversalTensorSquare_sg20053

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,7,7,4,4,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18914 _root_.OAI.UniversalTensorSquare.sg20053

end UniversalTensorSquare
end
end OAI
