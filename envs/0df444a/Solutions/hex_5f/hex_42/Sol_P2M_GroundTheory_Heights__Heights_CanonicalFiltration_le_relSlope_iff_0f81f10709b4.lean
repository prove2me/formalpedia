-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CanonicalFiltration_le_relSlope_iff_0f81f10709b4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:18:09.623131+00:00
-- url     : https://prove2.me/submissions/a40ff1d4-704e-4e97-8d44-a6c76aa509d8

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
    s ≤ E.relSlope F H ↔ E.normDegree F - s * E.rank F ≤ E.normDegree H - s * E.rank H := by
  have hpos : (0 : ℝ) < (E.rank H : ℝ) - E.rank F := sub_pos.mpr (by exact_mod_cast h)
  rw [HermitianBundle.relSlope, le_div_iff₀ hpos, mul_sub]
  constructor <;> intro h' <;> linarith
end GroundTheory.Heights₂.Heights.CanonicalFiltration
