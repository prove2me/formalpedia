-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18971
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:45.228275+00:00
-- url     : https://prove2.me/submissions/a358a28b-1d9e-4659-be20-6b5063db435b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_cd.hex_eb.Thm_OAI_UniversalTensorSquare_sg4285
import Theorems.hex_34.hex_5e.Thm_OAI_UniversalTensorSquare_sg3533

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,7,2,2,2,2,1,1,1,1,1,1,1,1,1] [8,6,3,3,3,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4285 _root_.OAI.UniversalTensorSquare.sg3533

end UniversalTensorSquare
end
end OAI
