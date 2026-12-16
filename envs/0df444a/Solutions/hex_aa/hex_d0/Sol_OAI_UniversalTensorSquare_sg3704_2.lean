-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3704
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:21:35.729612+00:00
-- url     : https://prove2.me/submissions/97ff50bf-eb4d-4dc1-8b0c-b44966066add

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_50.Thm_OAI_UniversalTensorSquare_sg179
import Theorems.hex_84.hex_d2.Thm_OAI_UniversalTensorSquare_sg371

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,2,2,2] [4,3,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg179 _root_.OAI.UniversalTensorSquare.sg371

end UniversalTensorSquare
end
end OAI
