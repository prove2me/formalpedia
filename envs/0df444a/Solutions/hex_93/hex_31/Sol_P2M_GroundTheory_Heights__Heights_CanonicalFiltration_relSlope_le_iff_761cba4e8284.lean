-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CanonicalFiltration_relSlope_le_iff_761cba4e8284
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:23:28.446425+00:00
-- url     : https://prove2.me/submissions/4bfb3096-d1e2-4d12-affb-23acf5fca63e

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration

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
    E.relSlope F H ≤ s ↔ E.normDegree H - s * E.rank H ≤ E.normDegree F - s * E.rank F := by
  have hpos : (0 : ℝ) < (E.rank H : ℝ) - E.rank F := sub_pos.mpr (by exact_mod_cast h)
  rw [HermitianBundle.relSlope, div_le_iff₀ hpos, mul_sub]
  constructor <;> intro h' <;> linarith
end GroundTheory.Heights₂.Heights.CanonicalFiltration
