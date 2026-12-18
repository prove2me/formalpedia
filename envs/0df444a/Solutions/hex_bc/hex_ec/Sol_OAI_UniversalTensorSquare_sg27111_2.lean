-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27111
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:37.467567+00:00
-- url     : https://prove2.me/submissions/98283abf-974e-4f5c-8472-e8d8e9c58f33

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_eb.hex_33.Thm_OAI_UniversalTensorSquare_sg5023
import Theorems.hex_74.hex_c2.Thm_OAI_UniversalTensorSquare_sg8861

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,4,4,4,3,2,2,2,2,1,1] := by
  have h12 : RowSquare [5,4,3,2,1,1,1,1,1,1,1,1] [8,7,4,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10 _root_.OAI.UniversalTensorSquare.sg5023
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8861

end UniversalTensorSquare
end
end OAI
