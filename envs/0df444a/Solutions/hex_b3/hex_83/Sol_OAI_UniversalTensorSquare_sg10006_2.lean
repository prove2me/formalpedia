-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10006
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:40.333256+00:00
-- url     : https://prove2.me/submissions/da244194-c245-4754-b666-c95dee4b6a28

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_58.hex_2e.Thm_OAI_UniversalTensorSquare_sg5864

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [8,5,3,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg5864

end UniversalTensorSquare
end
end OAI
