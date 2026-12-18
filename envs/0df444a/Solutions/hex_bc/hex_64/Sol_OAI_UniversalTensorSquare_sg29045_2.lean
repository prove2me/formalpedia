-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29045
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:46.413741+00:00
-- url     : https://prove2.me/submissions/0cce78b1-feaf-46e1-b66c-7d3606177102

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7a.hex_05.Thm_OAI_UniversalTensorSquare_sg8429
import Theorems.hex_61.hex_08.Thm_OAI_UniversalTensorSquare_sg10477

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,6,5,5,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8429 _root_.OAI.UniversalTensorSquare.sg10477

end UniversalTensorSquare
end
end OAI
