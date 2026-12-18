-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11921
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:03.624478+00:00
-- url     : https://prove2.me/submissions/3327f9d3-4941-41ca-8440-9db7630f5b8d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2e.hex_c7.Thm_OAI_UniversalTensorSquare_sg241
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_33.hex_ee.Thm_OAI_UniversalTensorSquare_sg2048

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,4,3,2,2,2,2,2,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [5,5,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg241 _root_.OAI.UniversalTensorSquare.sg4
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2048

end UniversalTensorSquare
end
end OAI
