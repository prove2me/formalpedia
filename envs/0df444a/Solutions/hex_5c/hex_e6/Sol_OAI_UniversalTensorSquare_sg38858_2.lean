-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38858
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:00.632867+00:00
-- url     : https://prove2.me/submissions/c2726140-01a0-4b7e-8ac1-ebcb710b8e6c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_a9.Thm_OAI_UniversalTensorSquare_sg20640
import Theorems.hex_26.hex_12.Thm_OAI_UniversalTensorSquare_sg16727

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,9,6,6,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20640 _root_.OAI.UniversalTensorSquare.sg16727

end UniversalTensorSquare
end
end OAI
