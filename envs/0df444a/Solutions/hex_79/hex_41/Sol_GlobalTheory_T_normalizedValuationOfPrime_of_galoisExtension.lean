-- Prove2me | solution 1 for GlobalTheory.T.normalizedValuationOfPrime_of_galoisExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:51:07.563558+00:00
-- url     : https://prove2.me/submissions/979c047c-a30a-4d2c-89e6-dc3171ceff14

import Mathlib
import Definitions.hex_a0.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationOfPrimeOfGaloisExtension
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationOfPrimeOfGaloisExtensionStatement
import Theorems.hex_14.hex_a2.Thm_GlobalTheory_PMon_Ram_ordIs_of_ordIs_ext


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
theorem _root_.solution : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (p E : ℕ), OrdIs L p E → ∃ e : ℕ, OrdIs F p e ∧ E = ramificationIndex F L * e ∧ ramificationIndex F L = Nat.card ↥(lowerRamificationGroup F L 0) := by
  first | exact @GlobalTheory.PMon.Ram.ordIs_of_ordIs_ext | exact GlobalTheory.PMon.Ram.ordIs_of_ordIs_ext | (intros; apply GlobalTheory.PMon.Ram.ordIs_of_ordIs_ext <;> assumption)
end _root_.GlobalTheory.T
