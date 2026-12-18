-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9851
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:28.550551+00:00
-- url     : https://prove2.me/submissions/a67f21c2-b59b-4dc3-a575-6c38f65b1570

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_ae.Thm_OAI_UniversalTensorSquare_sg1377
import Theorems.hex_66.hex_51.Thm_OAI_UniversalTensorSquare_sg1338

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,6,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1377 _root_.OAI.UniversalTensorSquare.sg1338

end UniversalTensorSquare
end
end OAI
