-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22065
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:18.892877+00:00
-- url     : https://prove2.me/submissions/5da34144-8f04-4a72-8476-690f45b8ec02

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_71.hex_fd.Thm_OAI_UniversalTensorSquare_sg6409
import Theorems.hex_b1.hex_56.Thm_OAI_UniversalTensorSquare_sg6821

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,8,5,4,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6409 _root_.OAI.UniversalTensorSquare.sg6821

end UniversalTensorSquare
end
end OAI
