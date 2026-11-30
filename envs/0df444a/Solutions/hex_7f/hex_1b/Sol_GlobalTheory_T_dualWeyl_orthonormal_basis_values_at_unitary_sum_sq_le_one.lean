-- Prove2me | solution 1 for GlobalTheory.T.dualWeyl_orthonormal_basis_values_at_unitary_sum_sq_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:41:37.077959+00:00
-- url     : https://prove2.me/submissions/82b38195-964b-4e45-a29e-cb25a44e8eca

import Mathlib
import Definitions.hex_7c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylOrthonormalBasisValuesAtUnitarySumSqLeOn
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_4b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylOrthonormalBasisValuesAtUnitarySumSqLeOnStatement
import Theorems.hex_c4.hex_8d.Thm_GlobalTheory_DualWeyl_EvBound_sum_sq_norm_evalAt_onBasis_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (la : Fin n → ℕ), Antitone la → ∀ u : UN n, ∑ i, ‖evalAt u.1 (((toSpace la).symm (onBasis la i) : nabla la ℂ) : Pol n ℂ)‖ ^ 2 ≤ 1 := by
  first | exact @GlobalTheory.DualWeyl.EvBound.sum_sq_norm_evalAt_onBasis_le_one | exact GlobalTheory.DualWeyl.EvBound.sum_sq_norm_evalAt_onBasis_le_one | (intros; apply GlobalTheory.DualWeyl.EvBound.sum_sq_norm_evalAt_onBasis_le_one <;> assumption)
end _root_.GlobalTheory.T
