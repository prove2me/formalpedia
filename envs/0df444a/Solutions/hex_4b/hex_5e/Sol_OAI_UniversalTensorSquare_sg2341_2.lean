-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2341
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:05:06.835201+00:00
-- url     : https://prove2.me/submissions/d82e42c8-a80b-49aa-9019-c50aa0ecf6ee

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fc.hex_e6.Thm_OAI_UniversalTensorSquare_sg975
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,4,2] [3,3,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg975 _root_.OAI.UniversalTensorSquare.sg4

end UniversalTensorSquare
end
end OAI
