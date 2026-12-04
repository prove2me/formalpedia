-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.sqrt_zpow_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:18:11.540565+00:00
-- url     : https://prove2.me/submissions/4341d9c0-345c-40b7-b88a-c01f17d50a73

import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt MeasureTheory NumberField
noncomputable section
namespace Formalism.FourierDecayAlt.P.FormNormSumIdentities
theorem _root_.solution (y : ℝ) (hy : 0 ≤ y) (a b : ℤ) : √(y ^ (2 * a * b)) = y ^ (a * b) := by
  rw [show 2 * a * b = (a * b) * 2 by ring, zpow_mul, zpow_two, Real.sqrt_mul_self (zpow_nonneg hy _)]
end Formalism.FourierDecayAlt.P.FormNormSumIdentities
