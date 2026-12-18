-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7243
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:33.278485+00:00
-- url     : https://prove2.me/submissions/73fad1df-e92f-4db5-8687-5227fd501272

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_cb.hex_81.Thm_OAI_UniversalTensorSquare_sg838
import Theorems.hex_39.hex_33.Thm_OAI_UniversalTensorSquare_sg1000

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1] [4,4,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg838 _root_.OAI.UniversalTensorSquare.sg1000

end UniversalTensorSquare
end
end OAI
