-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7982
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:39.821516+00:00
-- url     : https://prove2.me/submissions/ea7522d5-6fd0-4464-bc8c-802670f3b2f1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_80.hex_ba.Thm_OAI_UniversalTensorSquare_sg2132
import Theorems.hex_6b.hex_39.Thm_OAI_UniversalTensorSquare_sg115

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,2,2,2,1,1] [8,4,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2132 _root_.OAI.UniversalTensorSquare.sg115

end UniversalTensorSquare
end
end OAI
