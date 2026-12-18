-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39858
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:54.360396+00:00
-- url     : https://prove2.me/submissions/d8acd7aa-4c76-43ea-a91f-92c2f80eadf0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_00.hex_f2.Thm_OAI_UniversalTensorSquare_sg20814
import Theorems.hex_ed.hex_63.Thm_OAI_UniversalTensorSquare_sg16168

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,8,8,2,2,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20814 _root_.OAI.UniversalTensorSquare.sg16168

end UniversalTensorSquare
end
end OAI
