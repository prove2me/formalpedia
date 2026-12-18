-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34753
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:10:43.208763+00:00
-- url     : https://prove2.me/submissions/451c3f9c-20a9-47a1-8c33-c9d7f125e2fa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a5.hex_f9.Thm_OAI_UniversalTensorSquare_sg20523
import Theorems.hex_7a.hex_ce.Thm_OAI_UniversalTensorSquare_sg17320

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,6,6,5,3,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20523 _root_.OAI.UniversalTensorSquare.sg17320

end UniversalTensorSquare
end
end OAI
