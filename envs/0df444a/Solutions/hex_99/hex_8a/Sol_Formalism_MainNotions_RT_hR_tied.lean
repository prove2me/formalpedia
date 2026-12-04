-- Prove2me | solution 1 for Formalism.MainNotions.RT.hR_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:28:34.997991+00:00
-- url     : https://prove2.me/submissions/349f9c36-9edd-4eef-b0ae-08238ab7a6e7

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Theorems.hex_aa.hex_9b.Thm_Formalism_MainNotions_RT_ramified_lines_of_level_zero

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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.GlobalTheoryTheory
variable (D : D7) (u : D.what₂.Word)
variable {D u}
variable {eps : ℝ}
namespace Formalism.MainNotions.RT
theorem _root_.solution (Fm : FamP eps) (tie : FamU Fm fun D u => FormsTwistCompatibilityFamily D u ∧ admS D u)
    (hF : ∀ (D : D7) (u : D.what₂.Word), FiSt0T D u) (hX : ∀ (D : D7) (u : D.what₂.Word), CrossDia0T D u)
    (hU : ∀ (D : D7) (u : D.what₂.Word), UnfAll0T D u) : FamU Fm LocalLatticeBases.HeckeRamifiedLevelZero := by
  obtain ⟨x0, hx0⟩ := tie
  refine ⟨x0, fun x hx hx1 i u hs => ?_⟩
  obtain ⟨hT, hA⟩ := hx0 x hx hx1 i u hs
  exact ramified_lines_of_level_zero (hF _ _ hT hA hs) (hX _ _ hT hA hs) (hU _ _ hT hA hs)
end Formalism.MainNotions.RT
