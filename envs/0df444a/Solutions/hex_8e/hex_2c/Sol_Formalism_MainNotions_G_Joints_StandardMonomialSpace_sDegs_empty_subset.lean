-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.sDegs_empty_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T10:02:54.05719+00:00
-- url     : https://prove2.me/submissions/8d2cd7ec-a7e4-4cb3-885b-d5a764701e74

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_00.hex_ca.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_C_mul_T
import Theorems.hex_bd.hex_05.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_sDegs_subset
import Theorems.hex_e8.hex_14.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_twistSub_empty
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
variable {R : Type} [CommRing R]
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution {ι : Type} {n : ℕ} (LL : Letters ι) (j : Fin n) (A : MvPolynomial (ι × Fin n) R) :
    ∀ k ∈ sDegs LL ∅ j A, k ∈ ({0} : Set ℤ) := by
  refine sDegs_subset LL ∅ j A _ fun m => ?_
  rw [twistSub_empty, coeff_map]
  have : coefL R n (coeff m A) = LaurentPolynomial.C (algebraMap (MvPolynomial (Fin n × Fin n) R) (GLCoord R n)
      (C (coeff m A))) * LaurentPolynomial.T 0 := by
    rw [LaurentPolynomial.T_zero, mul_one]; rfl
  rw [this]
  exact SuppIn.C_mul_T _ _ rfl
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
