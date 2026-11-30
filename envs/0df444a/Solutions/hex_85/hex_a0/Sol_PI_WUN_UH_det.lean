-- Prove2me | solution 1 for PI.WUN.UH_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:55:28.968391+00:00
-- url     : https://prove2.me/submissions/31967c07-05ed-4d2d-b611-4d5e4add7a01

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c0.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_UnitNorm_UnrealifyRealify
import Theorems.hex_72.hex_03.Thm_PI_WUN_Hpk_unit
import Theorems.hex_6a.hex_e9.Thm_Formalism_QuantumDeterminants_uHGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open PI PI.WUN
open Formalism.QuantumDeterminants
open Formalism.MainNotions.S (haarLie lieE lieOf unrealify realifyFun)
variable {k r : ℕ}
namespace PI.WUN
theorem _root_.solution {a : Mx k r} (ha : a ∈ UH (Hpk k r)) : IsUnit a.det :=
  ((uHGroup _ _ (Hpk_unit k r)).2.2 a ha).1
end PI.WUN
