-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg14386
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:37.594132+00:00
-- url     : https://prove2.me/submissions/dc96f809-b05b-4e06-a8af-722196545296

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d7.hex_b8.Thm_OAI_UniversalTensorSquare_sg2893
import Theorems.hex_92.hex_a9.Thm_OAI_UniversalTensorSquare_sg2302

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,2,2,1,1,1,1,1,1,1,1,1,1] [8,6,4,4,4,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2893 _root_.OAI.UniversalTensorSquare.sg2302

end UniversalTensorSquare
end
end OAI
