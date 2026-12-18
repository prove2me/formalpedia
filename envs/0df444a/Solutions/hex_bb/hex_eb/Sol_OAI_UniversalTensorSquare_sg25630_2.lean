-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25630
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:26.049626+00:00
-- url     : https://prove2.me/submissions/5ce5c8e8-5eb1-4d63-bd0a-f155d6359a59

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7b.hex_a1.Thm_OAI_UniversalTensorSquare_sg8538
import Theorems.hex_0a.hex_f3.Thm_OAI_UniversalTensorSquare_sg10100

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,6,5,5,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8538 _root_.OAI.UniversalTensorSquare.sg10100

end UniversalTensorSquare
end
end OAI
