-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg15653
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:09.967737+00:00
-- url     : https://prove2.me/submissions/454425ac-f958-4524-bec7-b5006064d59a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_82.hex_cd.Thm_OAI_UniversalTensorSquare_sg12
import Theorems.hex_6f.hex_91.Thm_OAI_UniversalTensorSquare_sg12954

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,3,2,2,2,2,2,1,1] [6,2,2,2,2,2,2,2,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12 _root_.OAI.UniversalTensorSquare.sg12954

end UniversalTensorSquare
end
end OAI
