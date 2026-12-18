-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12006
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:51:02.474484+00:00
-- url     : https://prove2.me/submissions/f65529da-32ed-420e-b9c9-abce103658a6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_b4.Thm_OAI_UniversalTensorSquare_sg808
import Theorems.hex_49.hex_76.Thm_OAI_UniversalTensorSquare_sg2552

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,5,5,4,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg808 _root_.OAI.UniversalTensorSquare.sg2552

end UniversalTensorSquare
end
end OAI
