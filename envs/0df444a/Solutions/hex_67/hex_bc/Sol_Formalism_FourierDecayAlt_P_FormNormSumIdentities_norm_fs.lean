-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.norm_fs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:36:29.697757+00:00
-- url     : https://prove2.me/submissions/be6efa79-65fd-4342-b907-36a98042e28c

import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi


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
theorem _root_.solution (r : ℕ) (g : ℝ) (hg : 0 < g) (b s : ℕ) (t : ℂ) :
    ‖GermFibreKernels.fs r g b s t‖ = (g / (2 * Real.pi)) ^ S6.nuBlock (r : ℤ) (b : ℤ) (s : ℤ) * ‖t‖ := by
  unfold GermFibreKernels.fs
  have hq : (0 : ℝ) < g / (2 * Real.pi) := div_pos hg (by positivity)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (zpow_pos hq _)]
end Formalism.FourierDecayAlt.P.FormNormSumIdentities
