-- Prove2me | solution 1 for GlobalTheory.AdeleEv.exists_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:03:03.901899+00:00
-- url     : https://prove2.me/submissions/382ccce1-dfbc-4f11-a780-2a356b43685e

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEmbeddingIntegerLeOne
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
import Definitions.hex_27.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLevFnPow
import Theorems.hex_6c.hex_21.Thm_GlobalTheory_exists_finite_intermediateField_range_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct Formalism.L2.DIV
open GlobalTheory GlobalTheory.AdeleEv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.AdeleEv
theorem _root_.solution (L : Type) [Field L] [NumberField L] (e : L →+* PadicAlgCl l) {M : ℕ} (hM : 0 < M) :
    ∃ K : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] K ∧ (∀ x, e x ∈ K) ∧ ∀ z, z ^ M = 1 → z ∈ K := by
  classical
  obtain ⟨K₁, h₁, h₂⟩ := GlobalTheory.exists_finite_intermediateField_range_le L l e
  let S : Set (PadicAlgCl l) := (Polynomial.nthRoots M (1 : PadicAlgCl l)).toFinset
  haveI : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨K₁ ⊔ IntermediateField.adjoin ℚ_[l] S, inferInstance, fun x => (le_sup_left : K₁ ≤ _) (h₂ x), fun z hz => ?_⟩
  refine (le_sup_right : IntermediateField.adjoin ℚ_[l] S ≤ _) (IntermediateField.subset_adjoin _ _ ?_)
  exact Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots hM).2 hz))
end GlobalTheory.AdeleEv
