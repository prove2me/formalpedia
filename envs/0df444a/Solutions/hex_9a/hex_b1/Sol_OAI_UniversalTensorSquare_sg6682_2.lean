-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6682
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:32:53.468732+00:00
-- url     : https://prove2.me/submissions/03099b4d-4276-4c12-8d11-98a88199d320

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_dc.hex_90.Thm_OAI_UniversalTensorSquare_sg943
import Theorems.hex_55.hex_00.Thm_OAI_UniversalTensorSquare_sg1039

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,2,1,1,1,1,1,1,1] [5,5,4,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg943 _root_.OAI.UniversalTensorSquare.sg1039

end UniversalTensorSquare
end
end OAI
