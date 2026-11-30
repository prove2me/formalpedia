-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mul_mL_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:11:16.877996+00:00
-- url     : https://prove2.me/submissions/196a99cf-20ef-4f26-9a99-24f95e4d58e9

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
import Definitions.hex_a4.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationBoundDetPowerFactor
import Definitions.hex_07.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GenericMatrixEvaluationDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type*} [CommRing R] {n : ℕ} {K : Type*} [CommRing K] (j : R →+* K)
  (g0 g0inv : Matrix (Fin n) (Fin n) K)
variable {g0 g0inv}
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (h : g0 * g0inv = 1) (a : GLCoord R n) :
    mul_mL j h (LaurentPolynomial.C a) = LaurentPolynomial.C (mul_sp j g0 g0inv h a) := by
  rw [← LaurentPolynomial.single_eq_C, mul_mL, AddMonoidAlgebra.mapRingHom_single]; rfl
end Formalism.MainNotions.G.GLWeightTheory
