-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31810
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:39.125734+00:00
-- url     : https://prove2.me/submissions/3af6738b-2282-4426-aa56-b103f8e5dc54

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_fc.hex_e3.Thm_OAI_UniversalTensorSquare_sg15286

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [13,6,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [2,2,2,2,1,1,1,1,1,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg15286

end UniversalTensorSquare
end
end OAI
