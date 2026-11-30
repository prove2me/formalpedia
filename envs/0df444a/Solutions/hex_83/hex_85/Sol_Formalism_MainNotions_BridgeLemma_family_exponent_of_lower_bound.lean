-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.family_exponent_of_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:56:22.013689+00:00
-- url     : https://prove2.me/submissions/81e90e23-920c-43a2-a6cb-87de73558704

import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_b5.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaBoundOnBoundary
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Theorems.hex_11.hex_e4.Thm_Formalism_MainNotions_BridgeLemma_level_exponent_of_lower_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
variable {eps : ℝ} {Fm : FamP eps}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {C0 Cg cb Cu cT CT C3' C4 : ℝ} (h40 : 40 ≤ sCl Fm) (hC : C3' + 3 ≤ C4)
    (h : LocalBesselAndTopKernel.LocalSplitExponents Fm C0 Cg cb Cu cT CT C3') : LocalBesselAndTopKernel.SchurOrthogonalityRealPlace Fm C0 Cg cb Cu cT CT C4 := by
  obtain ⟨x0, H⟩ := h
  exact ⟨x0, fun x hx i hh => level_exponent_of_lower_bound h40 hC hh (H x hx i hh)⟩
end Formalism.MainNotions.BridgeLemma
