-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29633
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:44.11149+00:00
-- url     : https://prove2.me/submissions/a0162ae5-ef12-4dc0-88d9-5d5e04f0670e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_b8.Thm_OAI_UniversalTensorSquare_sg8427
import Theorems.hex_e6.hex_72.Thm_OAI_UniversalTensorSquare_sg10400

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,4,4,4,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8427 _root_.OAI.UniversalTensorSquare.sg10400

end UniversalTensorSquare
end
end OAI
