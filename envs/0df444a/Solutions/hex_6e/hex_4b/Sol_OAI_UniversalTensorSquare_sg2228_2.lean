-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2228
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:46:37.375977+00:00
-- url     : https://prove2.me/submissions/9cb304be-35f0-434e-bcfb-66eef28f13c3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_5c.hex_b6.Thm_OAI_UniversalTensorSquare_sg880

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1] [4,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg880

end UniversalTensorSquare
end
end OAI
