-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg202
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:30:10.889737+00:00
-- url     : https://prove2.me/submissions/4e3327d8-3356-4cc1-a052-573a7bcfdb22

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,2,1] [4,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10 _root_.OAI.UniversalTensorSquare.sg5

end UniversalTensorSquare
end
end OAI
