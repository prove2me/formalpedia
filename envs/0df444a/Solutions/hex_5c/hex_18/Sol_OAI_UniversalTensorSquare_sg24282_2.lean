-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24282
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:23.700684+00:00
-- url     : https://prove2.me/submissions/67256d9c-7899-41ed-b258-029b42ffd0dc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ea.hex_b2.Thm_OAI_UniversalTensorSquare_sg8430
import Theorems.hex_5a.hex_d9.Thm_OAI_UniversalTensorSquare_sg10222

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,5,5,4,4,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8430 _root_.OAI.UniversalTensorSquare.sg10222

end UniversalTensorSquare
end
end OAI
