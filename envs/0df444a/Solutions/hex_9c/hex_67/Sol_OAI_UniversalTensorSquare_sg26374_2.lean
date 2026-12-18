-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26374
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:33:08.584094+00:00
-- url     : https://prove2.me/submissions/953904b6-9203-4b93-9a51-a28ee6defc53

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_9e.Thm_OAI_UniversalTensorSquare_sg11469
import Theorems.hex_aa.hex_be.Thm_OAI_UniversalTensorSquare_sg6948

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,4,4,2,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11469 _root_.OAI.UniversalTensorSquare.sg6948

end UniversalTensorSquare
end
end OAI
