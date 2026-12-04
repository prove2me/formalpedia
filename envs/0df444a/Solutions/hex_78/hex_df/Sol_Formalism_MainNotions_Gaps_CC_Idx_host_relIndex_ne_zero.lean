-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Idx.host_relIndex_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:21:23.551019+00:00
-- url     : https://prove2.me/submissions/af48709c-1f2e-4b88-83a6-8826fcce82e1

import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_f7.hex_5a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountIdx
import Theorems.hex_d6.hex_a6.Thm_Formalism_MainNotions_Gaps_CC_Idx_IdxHyp_relIndex_ne_zero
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
    ((hostPar H T pz piG).U S).relIndex (levelAfL (Examples₂.conjF H) 1 (Formalism.MainNotions.StandardLattice.stdLat H.E R.k)) ≠ 0 :=
  (idxHyp_host H T pz piG h).relIndex_ne_zero S
end Formalism.MainNotions.Gaps.CC.Idx
