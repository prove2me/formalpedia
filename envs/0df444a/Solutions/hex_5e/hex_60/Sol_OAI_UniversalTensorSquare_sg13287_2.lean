-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13287
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:54.478908+00:00
-- url     : https://prove2.me/submissions/92743997-035c-43b6-8ed2-0441b9b68484

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ce.hex_cd.Thm_OAI_UniversalTensorSquare_sg86
import Theorems.hex_23.hex_30.Thm_OAI_UniversalTensorSquare_sg6874

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [8,5,3,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg86 _root_.OAI.UniversalTensorSquare.sg6874

end UniversalTensorSquare
end
end OAI
