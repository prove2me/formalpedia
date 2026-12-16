-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6642
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:30:32.616814+00:00
-- url     : https://prove2.me/submissions/3b9365e7-ca4e-4226-ba1a-48323544a5f0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_dc.hex_90.Thm_OAI_UniversalTensorSquare_sg943
import Theorems.hex_37.hex_18.Thm_OAI_UniversalTensorSquare_sg1033

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,2,1,1,1,1,1,1,1] [4,4,4,4,4] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg943 _root_.OAI.UniversalTensorSquare.sg1033

end UniversalTensorSquare
end
end OAI
