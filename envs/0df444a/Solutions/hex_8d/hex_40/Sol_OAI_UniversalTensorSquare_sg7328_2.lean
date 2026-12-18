-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7328
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:35:00.952489+00:00
-- url     : https://prove2.me/submissions/83c28067-1dbe-44b2-92f1-b116f0e48bc4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_84.hex_d2.Thm_OAI_UniversalTensorSquare_sg371
import Theorems.hex_ca.hex_10.Thm_OAI_UniversalTensorSquare_sg1762

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,1,1,1,1,1,1,1,1] [5,4,3,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg371 _root_.OAI.UniversalTensorSquare.sg1762

end UniversalTensorSquare
end
end OAI
