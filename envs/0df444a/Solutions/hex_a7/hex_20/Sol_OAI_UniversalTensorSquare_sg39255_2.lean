-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39255
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:56.96836+00:00
-- url     : https://prove2.me/submissions/2df414ac-2407-4d8f-afcf-e1a30461fca4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ae.hex_3d.Thm_OAI_UniversalTensorSquare_sg20506
import Theorems.hex_9c.hex_64.Thm_OAI_UniversalTensorSquare_sg17509

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,6,6,6,4,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20506 _root_.OAI.UniversalTensorSquare.sg17509

end UniversalTensorSquare
end
end OAI
