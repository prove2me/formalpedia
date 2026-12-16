-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1348
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:43:49.048484+00:00
-- url     : https://prove2.me/submissions/27296c5c-9cb0-4126-ba0b-1ec0d3a36c31

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_73.hex_2e.Thm_OAI_UniversalTensorSquare_sg520

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,1,1,1,1,1] [4,4,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg520

end UniversalTensorSquare
end
end OAI
