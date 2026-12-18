-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12925
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:33.666374+00:00
-- url     : https://prove2.me/submissions/d84689f8-7223-4332-9e13-3698cf9bc801

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7a.hex_85.Thm_OAI_UniversalTensorSquare_sg1754
import Theorems.hex_90.hex_23.Thm_OAI_UniversalTensorSquare_sg2706

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,2,2,1,1,1,1,1,1,1,1,1] [3,3,3,3,2,2,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1754 _root_.OAI.UniversalTensorSquare.sg2706

end UniversalTensorSquare
end
end OAI
