-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GridSeparation_norm_of_pow_eq_one_322b4ddccb25
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:19:44.51065+00:00
-- url     : https://prove2.me/submissions/c1a61e27-9e9e-4bd3-a7af-53609f58b3b3

import Mathlib
import Definitions.hex_61.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGridSeparation
import Definitions.hex_bf.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRootGridLower
import Definitions.hex_95.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNormalLocusRep
import Definitions.hex_dc.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormBound
import Definitions.hex_62.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGridSeparation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GridSeparation
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GridSeparation
theorem _root_.solution {m : ℕ} (hm : 0 < m) {x : ℂ} (hx : x ^ m = 1) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg x) hm.ne').mp (by rw [← norm_pow, hx, norm_one])
end GroundTheory.Heights₂.Heights.HilbertSamuel.GridSeparation
