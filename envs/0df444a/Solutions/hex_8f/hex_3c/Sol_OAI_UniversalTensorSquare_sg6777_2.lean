-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6777
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:32:54.640868+00:00
-- url     : https://prove2.me/submissions/767eb2eb-2031-4829-a040-cbbc2543dc45

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_c8.Thm_OAI_UniversalTensorSquare_sg958
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,2,1,1,1,1,1,1,1] [4,4,3,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg958 _root_.OAI.UniversalTensorSquare.sg1001

end UniversalTensorSquare
end
end OAI
