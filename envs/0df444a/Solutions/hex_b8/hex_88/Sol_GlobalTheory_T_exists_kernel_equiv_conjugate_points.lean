-- Prove2me | solution 1 for GlobalTheory.T.exists_kernel_equiv_conjugate_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:46:06.877799+00:00
-- url     : https://prove2.me/submissions/36d8a23b-9b30-424e-82a0-42b14b340854

import Mathlib
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelEquivConjugatePoints
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_61.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelEquivConjugatePointsStatement
import Theorems.hex_b6.hex_cd.Thm_GlobalTheory_ConjPoint_exists_equiv_kerReps_isConj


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
theorem _root_.solution : ∀ (L : PeriodPair) (σ : ℂ ≃+* ℂ) (α : ℂ) (S S' : Finset ℂ), L.g₂ = σ L.g₂ → L.g₃ = σ L.g₃ → MulStable L α → IsKerReps L α S → IsKerReps L (σ α) S' → ∃ e : S ≃ S', ∀ t : S, GlobalTheory.ConjPoint.IsConj L L σ (t : ℂ) (e t : ℂ) := by
  first | exact @GlobalTheory.ConjPoint.exists_equiv_kerReps_isConj | exact GlobalTheory.ConjPoint.exists_equiv_kerReps_isConj | (intros; apply GlobalTheory.ConjPoint.exists_equiv_kerReps_isConj <;> assumption)
end _root_.GlobalTheory.T
