-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38265
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:47:54.909581+00:00
-- url     : https://prove2.me/submissions/673f3a33-45ae-4671-83fa-2c131312ff6b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_8b.hex_92.Thm_OAI_UniversalTensorSquare_sg15610
import Theorems.hex_e8.hex_70.Thm_OAI_UniversalTensorSquare_sg19294

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,8,6,5,4,2,2,2,1,1,1] := by
  have h12 : RowSquare [8,6,3,3,2,2,1,1,1,1,1,1,1] [5,4,3,3,3,3,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg15610
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg19294

end UniversalTensorSquare
end
end OAI
