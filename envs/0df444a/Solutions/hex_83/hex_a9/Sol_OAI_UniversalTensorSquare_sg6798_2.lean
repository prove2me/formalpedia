-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6798
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:29.234974+00:00
-- url     : https://prove2.me/submissions/deb800ac-4b3a-4758-a81b-a47cbdf35641

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_31.hex_b0.Thm_OAI_UniversalTensorSquare_sg589
import Theorems.hex_a6.hex_31.Thm_OAI_UniversalTensorSquare_sg1419

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,2,1,1,1,1,1,1,1] [5,4,4,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg589 _root_.OAI.UniversalTensorSquare.sg1419

end UniversalTensorSquare
end
end OAI
