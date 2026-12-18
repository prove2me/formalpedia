-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21671
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:48.83049+00:00
-- url     : https://prove2.me/submissions/81b5588b-d8dd-49db-98c4-beaaf9c4b0f4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_05.hex_e3.Thm_OAI_UniversalTensorSquare_sg6410
import Theorems.hex_37.hex_28.Thm_OAI_UniversalTensorSquare_sg6788

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [7,7,7,7,7,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6410 _root_.OAI.UniversalTensorSquare.sg6788

end UniversalTensorSquare
end
end OAI
