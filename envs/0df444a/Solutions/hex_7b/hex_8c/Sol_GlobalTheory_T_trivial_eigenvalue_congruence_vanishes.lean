-- Prove2me | solution 1 for GlobalTheory.T.trivial_eigenvalue_congruence_vanishes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:16:01.099134+00:00
-- url     : https://prove2.me/submissions/4f5ebeee-7842-4340-9a10-ddf12e7da4f9

import Mathlib
import Definitions.hex_b3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TrivialEigenvalueCongruenceVanishes
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_c3.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TrivialEigenvalueCongruenceVanishesStatement
import Theorems.hex_be.hex_75.Thm_GlobalTheory_KZ_H3_lam_fst_eq_zero_of_triv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime], ∀ (E : Type) [Field E] [Algebra ℤ_[l] E], Function.Injective (algebraMap ℤ_[l] E) → ∀ (w : ℕ) (Γ : Subgroup SL(2, ℤ)) (M₀ : ℕ), 0 < M₀ → CongruenceSubgroup.Gamma M₀ ≤ Γ → ∀ p ∈ abelian₂ X l E, p.2 ∈ Triv E w Γ → p.1 = 0 := by
  first | exact @GlobalTheory.KZ.H3.lam_fst_eq_zero_of_triv | exact GlobalTheory.KZ.H3.lam_fst_eq_zero_of_triv | (intros; apply GlobalTheory.KZ.H3.lam_fst_eq_zero_of_triv <;> assumption)
end _root_.GlobalTheory.T
