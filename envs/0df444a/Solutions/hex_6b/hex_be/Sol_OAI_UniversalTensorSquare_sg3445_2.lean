-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3445
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:59.028797+00:00
-- url     : https://prove2.me/submissions/5981b713-6392-4f8b-a7a8-a5d1111d8e08

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_de.hex_ca.Thm_OAI_UniversalTensorSquare_sg480
import Theorems.hex_01.hex_f8.Thm_OAI_UniversalTensorSquare_sg91

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,3,2] [5,4,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg480 _root_.OAI.UniversalTensorSquare.sg91

end UniversalTensorSquare
end
end OAI
