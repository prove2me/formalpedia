-- Prove2me | solution 1 for Formalism.MainNotions.RT.slope_line_under_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:59:33.938987+00:00
-- url     : https://prove2.me/submissions/e434d4d8-d0cc-427a-b1e5-4b7ee586f71a

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Definitions.hex_4c.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_LemmaBSecondBranchOfLength
import Theorems.hex_ca.hex_f4.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_slope_formula_of_character_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT
open Formalism.BasicNotions Classical
namespace Formalism.MainNotions.RT
theorem _root_.solution (D : D7) (u : D.what₂.Word) :
    product_first_zeroth_parts.HidaSetting D u → Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.FormsCompatible D u ∧ product_first_zeroth_parts.admS D u → product_first_zeroth_parts.SlopeLine D u := by
  rintro hS ⟨⟨Tf, hC⟩, hA⟩
  exact Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.slope_formula_of_character_finite hS Tf hC hA
end Formalism.MainNotions.RT
