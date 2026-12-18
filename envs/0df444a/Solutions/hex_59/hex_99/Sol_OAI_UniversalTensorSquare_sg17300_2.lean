-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg17300
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:34.683293+00:00
-- url     : https://prove2.me/submissions/3a00f10e-85d5-4db8-beee-a0332bb5f6d3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5f.hex_fb.Thm_OAI_UniversalTensorSquare_sg3554
import Theorems.hex_4d.hex_7c.Thm_OAI_UniversalTensorSquare_sg4309

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,3,3,2,2,1,1,1,1,1,1,1,1,1] [7,7,6,4,4,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3554 _root_.OAI.UniversalTensorSquare.sg4309

end UniversalTensorSquare
end
end OAI
