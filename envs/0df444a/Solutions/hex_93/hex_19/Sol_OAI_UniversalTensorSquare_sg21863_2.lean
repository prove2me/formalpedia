-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21863
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:57:56.555482+00:00
-- url     : https://prove2.me/submissions/f9716d88-d29b-44fe-b3be-5d30aeccbac6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_71.hex_fd.Thm_OAI_UniversalTensorSquare_sg6409
import Theorems.hex_83.hex_a9.Thm_OAI_UniversalTensorSquare_sg6798

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,7,5,4,4,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6409 _root_.OAI.UniversalTensorSquare.sg6798

end UniversalTensorSquare
end
end OAI
