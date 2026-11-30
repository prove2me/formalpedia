-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_lt_of_saturated_48adb8d35732
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:19:32.424159+00:00
-- url     : https://prove2.me/submissions/c5628331-5ff1-448f-92f7-c3abe9853b2e

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
import Theorems.hex_33.hex_77.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_le_of_saturated_of_rank_le_551116531864

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)
namespace GroundTheory.Heights₂.Heights.CanonicalFiltration
theorem _root_.solution {F H : Submodule (𝓞 K) E.carrier} (hF : E.Saturated F) (hFH : F < H) :
    E.rank F < E.rank H := by
  by_contra h
  exact hFH.not_ge (le_of_saturated_of_rank_le E hF hFH.le (not_lt.mp h))
end GroundTheory.Heights₂.Heights.CanonicalFiltration
