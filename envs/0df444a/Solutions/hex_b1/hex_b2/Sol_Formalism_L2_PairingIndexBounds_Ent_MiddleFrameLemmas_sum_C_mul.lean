-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.sum_C_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:45:21.745455+00:00
-- url     : https://prove2.me/submissions/9c71b8ef-218d-405c-ac7d-207080363801

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_9b.hex_eb.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ProdItePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
namespace Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
theorem _root_.solution {σ K : Type*} [CommRing K] (κ : K) (R0 : MvPolynomial σ K) (d : (σ →₀ ℕ) → K) :
    ∑ n ∈ (C κ * R0).support, d n * coeff n (C κ * R0) = κ * ∑ n ∈ R0.support, d n * coeff n R0 := by
  classical
  have hsub : (C κ * R0).support ⊆ R0.support := by
    intro n hn
    rw [mem_support_iff, coeff_C_mul] at hn
    rw [mem_support_iff]
    intro h0
    exact hn (by rw [h0, mul_zero])
  rw [Finset.sum_subset hsub, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [coeff_C_mul]; ring
  · intro n _ hn
    rw [notMem_support_iff.1 hn, mul_zero]
end Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
