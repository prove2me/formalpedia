-- Prove2me | solution 2 for GlobalTheory.T.finite_numberField_bdd_denom_conj_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:47:09.559507+00:00
-- url     : https://prove2.me/submissions/1bbfb677-4316-4685-9372-0e5cdabc812e

import Mathlib
import Definitions.hex_65.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNumberFieldBddDenomConjNormLeOne
import Definitions.hex_20.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernSum
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryFinitePartMulInjectiveRange
import Definitions.hex_aa.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNumberFieldBddDenomConjNormLeOneStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_b1.hex_bf.Thm_GlobalTheory_NumFin_finite_bdd_denom_conj_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (d : ℕ), 0 < d → {z : E | (∀ w : HeightOneSpectrum (𝓞 E), (d : w.adicCompletion E) * algebraMap E (w.adicCompletion E) z ∈ w.adicCompletionIntegers E) ∧ ∀ τ : E →+* ℂ, ‖τ z‖ ≤ 1}.Finite := by
  first | exact @GlobalTheory.NumFin.finite_bdd_denom_conj_le_one | exact GlobalTheory.NumFin.finite_bdd_denom_conj_le_one | (intros; apply GlobalTheory.NumFin.finite_bdd_denom_conj_le_one <;> assumption)
end _root_.GlobalTheory.T
