-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6409
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:30:31.977169+00:00
-- url     : https://prove2.me/submissions/82bae658-f711-4761-bff0-dc6854695bac

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_b4.Thm_OAI_UniversalTensorSquare_sg808
import Theorems.hex_a5.hex_76.Thm_OAI_UniversalTensorSquare_sg586

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1] [3,3,3,3,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg808 _root_.OAI.UniversalTensorSquare.sg586

end UniversalTensorSquare
end
end OAI
