-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg516
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:32:58.238914+00:00
-- url     : https://prove2.me/submissions/f6c90dcb-da29-483d-a82a-62f9d8007b27

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_a8.hex_8a.Thm_OAI_UniversalTensorSquare_sg65

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,3,3] [1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg65

end UniversalTensorSquare
end
end OAI
