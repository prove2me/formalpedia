-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CanonicalFiltration_relSlope_lt_iff_c9c578475d33
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:06:01.496125+00:00
-- url     : https://prove2.me/submissions/ed2bbf90-f99a-46a9-a775-e07be0592a09

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
import Theorems.hex_5f.hex_42.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_le_relSlope_iff_0f81f10709b4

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
theorem _root_.solution {F H : Submodule (𝓞 K) E.carrier} (h : E.rank F < E.rank H) (s : ℝ) :
    E.relSlope F H < s ↔ E.normDegree H - s * E.rank H < E.normDegree F - s * E.rank F := by
  rw [← not_le, le_relSlope_iff E h, not_le]
end GroundTheory.Heights₂.Heights.CanonicalFiltration
