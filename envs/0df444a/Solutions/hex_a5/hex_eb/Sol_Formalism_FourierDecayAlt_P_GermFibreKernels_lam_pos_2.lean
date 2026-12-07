-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.GermFibreKernels.lam_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:01:19.377489+00:00
-- url     : https://prove2.me/submissions/c119dbf6-6d6d-42dd-b22d-3a6a4f3beb8a

import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_ec.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiNegBetaL
import Definitions.hex_1c.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ToStdAppend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermFibreKernels
open Formalism.FourierDecayAlt NumberField
noncomputable section
theorem solution (g : ℝ) (hg : 0 < g) (n : ℤ) : 0 < (g / (2 * Real.pi)) ^ n := by 
  first | positivity | exact Real.exp_pos _ | exact Real.pi_pos
