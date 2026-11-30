-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.monomials_are_weight_vectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:13:37.232673+00:00
-- url     : https://prove2.me/submissions/b46dd18b-01c0-4784-824d-7fa39999555a

import Definitions.hex_2c.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialOperatorsGlRelations
import Definitions.hex_d2.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MonomialsAreWeightVectors
import Theorems.hex_7c.hex_d2.Thm_Formalism_MainNotions_G_GLWeightTheory_v2con_diag
import Theorems.hex_a7.hex_1f.Thm_Formalism_MainNotions_G_GLWeightTheory_v2con_coeff_diag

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
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution : MonomialsAreWeightVectors := by
  intro R _ _ ι _ LL n S
  constructor
  · intro m c
    rw [weightSp, Submodule.mem_iInf]
    intro a
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    change glAct R LL S a a (monomial m c) - _ = 0
    rw [v2con_diag, smul_monomial, smul_eq_mul, sub_self]
  · intro ν x hx m hm
    rw [weightSp, Submodule.mem_iInf] at hx
    funext a
    have h := hx a
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero] at h
    have h2 := congrArg (coeff m) h
    change coeff m (glAct R LL S a a x) = _ at h2
    rw [v2con_coeff_diag, coeff_smul, smul_eq_mul] at h2
    have hc : coeff m x ≠ 0 := mem_support_iff.mp hm
    have h3 := mul_right_cancel₀ hc h2
    exact_mod_cast h3
end Formalism.MainNotions.G.GLWeightTheory
