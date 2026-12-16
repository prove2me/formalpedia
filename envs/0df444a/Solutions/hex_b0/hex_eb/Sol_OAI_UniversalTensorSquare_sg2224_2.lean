-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2224
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:46:37.384363+00:00
-- url     : https://prove2.me/submissions/1d60c4fb-acff-4eb5-ac8c-28a47c4dd1e6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_98.hex_ed.Thm_OAI_UniversalTensorSquare_sg877

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1] [3,3,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg877

end UniversalTensorSquare
end
end OAI
