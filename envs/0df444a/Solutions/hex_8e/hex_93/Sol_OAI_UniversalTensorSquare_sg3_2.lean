-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:18:59.373496+00:00
-- url     : https://prove2.me/submissions/066a7c18-6c9f-4511-a997-ecc1ba9fa91d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [1,1,1] [3] :=
  rowSquare_join (by simp only [RowJoin]; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg2

end UniversalTensorSquare
end
end OAI
