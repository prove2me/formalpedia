-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4160
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:46.67056+00:00
-- url     : https://prove2.me/submissions/9639861a-66cf-45bd-b37f-263e853c5299

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_08.hex_18.Thm_OAI_UniversalTensorSquare_sg454

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,2,1,1,1,1] [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [4,2,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg454

end UniversalTensorSquare
end
end OAI
