-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3065
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:46.037966+00:00
-- url     : https://prove2.me/submissions/1c01d2b6-273a-4fca-843d-183df8a108d9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_e6.hex_d5.Thm_OAI_UniversalTensorSquare_sg178

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,2,1] [8,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [4,2,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg178

end UniversalTensorSquare
end
end OAI
