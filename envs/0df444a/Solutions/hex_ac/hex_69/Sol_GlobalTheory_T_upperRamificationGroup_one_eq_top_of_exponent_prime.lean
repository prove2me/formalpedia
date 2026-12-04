-- Prove2me | solution 1 for GlobalTheory.T.upperRamificationGroup_one_eq_top_of_exponent_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:58:42.77445+00:00
-- url     : https://prove2.me/submissions/4296b5c3-008e-4813-9a4d-2e4cfc9c32b7

import Mathlib
import Definitions.hex_0b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UpperRamificationGroupOneEqTopOfExponentPrime
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_cb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UpperRamificationGroupOneEqTopOfExponentPrimeStatement
import Theorems.hex_46.hex_5f.Thm_GlobalTheory_PMon_Ram_upperRamificationGroup_one_eq_top_of_exponent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F M : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] [Algebra F M] [ValuativeExtension F M] [FiniteDimensional F M] [IsGalois F M] (p e : ℕ), p.Prime → 0 < e → OrdIs F p e → upperRamificationGroup F M 0 = ⊤ → (∀ σ : M ≃ₐ[F] M, σ ^ p = 1) → upperRamificationGroup F M 1 = ⊤ := by
  first | exact @GlobalTheory.PMon.Ram.upperRamificationGroup_one_eq_top_of_exponent | exact GlobalTheory.PMon.Ram.upperRamificationGroup_one_eq_top_of_exponent | (intros; apply GlobalTheory.PMon.Ram.upperRamificationGroup_one_eq_top_of_exponent <;> assumption)
end _root_.GlobalTheory.T
