-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.G7.shiftPoly_minorAt
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T08:51:26.523083+00:00
-- url     : https://prove2.me/submissions/30cee6d0-7c63-4325-b1c5-04d61a0d5f3c

import Mathlib
import Definitions.hex_e8.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementAB
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_7a.hex_0f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BiHomSum
import Definitions.hex_a3.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DegLESum
import Definitions.hex_a9.hex_33.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_FinsuppStepInduction
import Theorems.hex_0d.hex_51.Thm_Formalism_InvariantFactorPaths_G7_shiftPoly_eq
import Theorems.hex_80.hex_b8.Thm_Formalism_InvariantFactorPaths_G7_shiftPoly_mul
import Theorems.hex_a3.hex_71.Thm_Formalism_InvariantFactorPaths_G7_shiftPoly_X
import Theorems.hex_5f.hex_4b.Thm_Formalism_InvariantFactorPaths_G7_shiftPoly_C
import Theorems.hex_aa.hex_b0.Thm_Formalism_InvariantFactorPaths_G7_shiftPoly_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
open Formalism.DworkPowerSeriesWeights (jetPair)
variable {K σ κ : Type} [Field K] [DecidableEq σ] [Fintype κ]
namespace Formalism.InvariantFactorPaths.G7
theorem _root_.solution {r0 r1 l : ℕ} (b : κ → σ × Fin r0 × Fin r1 → K) (s : σ)
    (T : Fin l → Fin r0 → K) (I : Fin l → Fin r1) :
    shiftPoly b (minorAt s T I) = (Matrix.of fun (i c : Fin l) =>
      ∑ a, MvPolynomial.C (MvPolynomial.C (T i a)) * shiftGen b (s, a, I c)).det := by
  rw [shiftPoly_eq, minorAt, AlgHom.map_det]
  congr 1
  refine Matrix.ext fun i c => ?_
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← shiftPoly_eq, shiftPoly_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [shiftPoly_mul, shiftPoly_C, shiftPoly_X]
end Formalism.InvariantFactorPaths.G7
