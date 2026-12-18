-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23335
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:34.9742+00:00
-- url     : https://prove2.me/submissions/c0a94009-c0d9-4821-9374-56b0fc227867

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fa.hex_1b.Thm_OAI_UniversalTensorSquare_sg6315
import Theorems.hex_9e.hex_91.Thm_OAI_UniversalTensorSquare_sg7387

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,7,4,4,3,3,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6315 _root_.OAI.UniversalTensorSquare.sg7387

end UniversalTensorSquare
end
end OAI
