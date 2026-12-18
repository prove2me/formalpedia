-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21847
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:57:55.994316+00:00
-- url     : https://prove2.me/submissions/13e0ced5-d6c5-414f-af3a-040ac1b75dfa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6c.hex_42.Thm_OAI_UniversalTensorSquare_sg6154
import Theorems.hex_ef.hex_d6.Thm_OAI_UniversalTensorSquare_sg7654

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,7,4,3,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6154 _root_.OAI.UniversalTensorSquare.sg7654

end UniversalTensorSquare
end
end OAI
