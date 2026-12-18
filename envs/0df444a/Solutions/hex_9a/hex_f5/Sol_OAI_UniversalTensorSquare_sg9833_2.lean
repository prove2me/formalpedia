-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9833
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:27.752669+00:00
-- url     : https://prove2.me/submissions/3029ae6d-054d-4e70-9352-39a4b6b9b251

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_76.hex_f6.Thm_OAI_UniversalTensorSquare_sg1386
import Theorems.hex_81.hex_23.Thm_OAI_UniversalTensorSquare_sg1331

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,5,4,4,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1386 _root_.OAI.UniversalTensorSquare.sg1331

end UniversalTensorSquare
end
end OAI
