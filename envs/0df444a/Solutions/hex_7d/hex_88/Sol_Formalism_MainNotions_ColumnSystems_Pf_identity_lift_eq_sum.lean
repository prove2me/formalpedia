-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.identity_lift_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T06:07:24.659532+00:00
-- url     : https://prove2.me/submissions/34ef00c9-edf5-4ea0-919e-38af6c14e75e

import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Theorems.hex_f4.hex_ff.Thm_Formalism_MainNotions_ColumnSystems_Pf_identity_lift_monomial
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_96.hex_bb.Thm_Formalism_MainNotions_ColumnSystems_Pf_C_mul_eq_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF X.p X.n') O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (w : O) (P : RHH O X) :
    lift1 X O w P = ∑ m ∈ P.support, monomial m (algebraMap O (KK O) (w ^ ndM X m) * P.coeff m) := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : (monomial m (P.coeff m) : RHH O X) = C (P.coeff m) * monomial m 1 := by
    rw [C_mul_monomial, mul_one]
  rw [e, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, identity_lift_monomial, ← C_mul_eq_smul, C_mul_monomial,
    C_mul_monomial, mul_one, mul_comm]
end Formalism.MainNotions.ColumnSystems.Pf
