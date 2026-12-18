-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28499
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:04.447263+00:00
-- url     : https://prove2.me/submissions/fbcab800-199b-4e6e-92f6-d3ea9f0b731b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f7.hex_de.Thm_OAI_UniversalTensorSquare_sg295
import Theorems.hex_23.hex_63.Thm_OAI_UniversalTensorSquare_sg20981
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,4,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [10,9,4,3,2,2,2,2,2,2,1,1] [9,5,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg295 _root_.OAI.UniversalTensorSquare.sg20981
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg4

end UniversalTensorSquare
end
end OAI
