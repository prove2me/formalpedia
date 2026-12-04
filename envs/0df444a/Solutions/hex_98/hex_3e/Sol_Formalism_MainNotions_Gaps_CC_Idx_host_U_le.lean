-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Idx.host_U_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:59:43.661958+00:00
-- url     : https://prove2.me/submissions/e5427fb5-3304-42db-9086-6227809a9917

import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_f7.hex_5a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountIdx
import Theorems.hex_6c.hex_a9.Thm_Formalism_MainNotions_Gaps_CC_Idx_IdxHyp_U_le
import Theorems.hex_2f.hex_51.Thm_Formalism_MainNotions_Gaps_CC_Idx_idxHyp_host

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Idx
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped TensorProduct
variable {R : Ranks} (H : Host R)
namespace Formalism.MainNotions.Gaps.CC.Idx
theorem _root_.solution (T : ℕ) (pz : 𝓞 H.E) (piG : Fin 2 → 𝓞 H.E) (h : LevHyp H T pz piG)
    (S : (hostPar H T pz piG).Splits) :
    (hostPar H T pz piG).U S ≤ levelAfL (Examples₂.conjF H) 1 (Formalism.MainNotions.StandardLattice.stdLat H.E R.k) :=
  (idxHyp_host H T pz piG h).U_le S
end Formalism.MainNotions.Gaps.CC.Idx
