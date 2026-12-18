-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31604
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:05:45.076708+00:00
-- url     : https://prove2.me/submissions/73518b9b-0fe1-45f1-bf89-64d3e1b7a717

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7d.hex_f3.Thm_OAI_UniversalTensorSquare_sg8726
import Theorems.hex_52.hex_1c.Thm_OAI_UniversalTensorSquare_sg9634

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [11,9,4,4,4,4,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8726 _root_.OAI.UniversalTensorSquare.sg9634

end UniversalTensorSquare
end
end OAI
