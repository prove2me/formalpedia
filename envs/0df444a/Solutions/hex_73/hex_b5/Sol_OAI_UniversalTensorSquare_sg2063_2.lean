-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2063
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:46:36.147288+00:00
-- url     : https://prove2.me/submissions/9a07b132-5793-48d1-b268-4726934cd9d6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_41.hex_d4.Thm_OAI_UniversalTensorSquare_sg35
import Theorems.hex_84.hex_d2.Thm_OAI_UniversalTensorSquare_sg371

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,1,1,1,1,1,1] [5,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg35 _root_.OAI.UniversalTensorSquare.sg371

end UniversalTensorSquare
end
end OAI
