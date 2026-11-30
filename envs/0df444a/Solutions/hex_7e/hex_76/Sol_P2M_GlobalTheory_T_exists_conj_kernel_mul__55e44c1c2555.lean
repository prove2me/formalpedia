-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_conj_kernel_mul__55e44c1c2555
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:02:31.504065+00:00
-- url     : https://prove2.me/submissions/e0394ce8-32e5-4bc2-aa32-6d8e6fa20a6a

import Mathlib
import Definitions.hex_06.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjKernelMul
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_a3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjKernelMulStatement
import Theorems.hex_47.hex_e1.Thm_GlobalTheory_CMModel_exists_conj_kernel_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (F : IntermediateField ℚ ℂ) (L : PeriodPair) (t : ℂ), p.Prime → p % 4 = 3 → 3 < p → Datum p F L t → ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ F, σ x = x) → ∃ c : ℕ, ¬ p ∣ c ∧ ∀ k : ℕ, GlobalTheory.ConjPoint.IsConj L L σ ((k : ℂ) * t) ((k : ℂ) * ((c : ℂ) * t)) := by
  first | exact @GlobalTheory.CMModel.exists_conj_kernel_mul | exact GlobalTheory.CMModel.exists_conj_kernel_mul | (intros; apply GlobalTheory.CMModel.exists_conj_kernel_mul <;> assumption)
end _root_.GlobalTheory.T
