-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_sphereMean_eq_8b9830c2c5f6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T08:40:40.516154+00:00
-- url     : https://prove2.me/submissions/bcf9d24e-bdc5-45ac-b5d6-5f2320e3268b

import Mathlib
import Definitions.hex_3f.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LogGaussNormSupportFinite
import Definitions.hex_f0.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HermitianDual
import Definitions.hex_e8.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegree
import Definitions.hex_26.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_IsProbabilityMeasureSphereLaw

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
open MvPolynomial NumberField MeasureTheory ProbabilityTheory TensorProduct ComplexAt
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (h : HermNorm n) (k : ℕ) (g : (Fin k × Fin n → ℂ) → ℝ) :
    sphereMean h k g = ⨍ u in sphereBall h k, g (sphereNormalize h k u) := rfl
end GroundTheory.Heights₂.Heights
