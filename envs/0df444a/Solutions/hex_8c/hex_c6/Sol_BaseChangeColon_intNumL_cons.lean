-- Prove2me | solution 1 for BaseChangeColon.intNumL_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:42:36.449862+00:00
-- url     : https://prove2.me/submissions/7cf93f63-10e1-48e9-a810-5867be794b07

import Mathlib
import Definitions.hex_4d.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BundleObjects
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_f2.hex_80.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLCons
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
namespace BaseChangeColon
theorem _root_.solution (F : Type) [Field F] (K : Type) [DecidableEq K] (ι : K → Type)
    (V : Ideal (MRing ι F)) (b : K → ℤ) (l : List (K → ℤ)) :
    intNumL F V (b :: l) = intNum F V (Matrix.vecCons b l.get) := by
  unfold intNumL intNum GroundTheory.Heights₂.Heights.NumbersDVR.mixedDiff
  rw [List.ofFn_get, List.ofFn_succ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_get]
end BaseChangeColon
