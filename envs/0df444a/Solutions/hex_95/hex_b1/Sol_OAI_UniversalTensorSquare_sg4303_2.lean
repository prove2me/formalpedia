-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4303
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:22:25.790193+00:00
-- url     : https://prove2.me/submissions/48b71dac-8628-40b8-98f3-ca97edf298f2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_f1.hex_b4.Thm_OAI_UniversalTensorSquare_sg808

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,4,2,1,1,1] [3,3,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg808

end UniversalTensorSquare
end
end OAI
