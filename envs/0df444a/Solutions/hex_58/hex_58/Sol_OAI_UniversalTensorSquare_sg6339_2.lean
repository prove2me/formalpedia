-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6339
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:02.723275+00:00
-- url     : https://prove2.me/submissions/4ad06ad6-33b8-4f4e-8eb0-d529d41cda94

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_1a.hex_31.Thm_OAI_UniversalTensorSquare_sg122

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,4,3,2] [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [3,3,3,2,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg122

end UniversalTensorSquare
end
end OAI
