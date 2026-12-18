-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9569
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:57:54.048853+00:00
-- url     : https://prove2.me/submissions/2a48aa36-fd7b-4cf1-a63d-8bc102f519bd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ca.hex_10.Thm_OAI_UniversalTensorSquare_sg1762
import Theorems.hex_f9.hex_fb.Thm_OAI_UniversalTensorSquare_sg1040

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [6,5,4,4,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1762 _root_.OAI.UniversalTensorSquare.sg1040

end UniversalTensorSquare
end
end OAI
