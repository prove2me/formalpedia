-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11942
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:24.779933+00:00
-- url     : https://prove2.me/submissions/9c528467-f6f0-4792-acda-4114f7579b28

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_c1.hex_65.Thm_OAI_UniversalTensorSquare_sg768
import Theorems.hex_c3.hex_94.Thm_OAI_UniversalTensorSquare_sg2061

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,4,4,3,3,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [4,3,3,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg768
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2061

end UniversalTensorSquare
end
end OAI
