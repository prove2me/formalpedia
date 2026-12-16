-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4401
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:22.463651+00:00
-- url     : https://prove2.me/submissions/268ddd05-0c3a-4588-be7e-5eb60d853550

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bc.hex_b5.Thm_OAI_UniversalTensorSquare_sg180
import Theorems.hex_4a.hex_18.Thm_OAI_UniversalTensorSquare_sg536

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,2,2,1] [4,4,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg180 _root_.OAI.UniversalTensorSquare.sg536

end UniversalTensorSquare
end
end OAI
