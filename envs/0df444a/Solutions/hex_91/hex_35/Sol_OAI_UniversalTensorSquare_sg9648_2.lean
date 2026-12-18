-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9648
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:57:54.810483+00:00
-- url     : https://prove2.me/submissions/3d0820b8-1a97-40be-b434-3198a5ba0f6f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d3.hex_d7.Thm_OAI_UniversalTensorSquare_sg5763
import Theorems.hex_08.hex_a1.Thm_OAI_UniversalTensorSquare_sg19

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [8,3,3,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5763 _root_.OAI.UniversalTensorSquare.sg19

end UniversalTensorSquare
end
end OAI
