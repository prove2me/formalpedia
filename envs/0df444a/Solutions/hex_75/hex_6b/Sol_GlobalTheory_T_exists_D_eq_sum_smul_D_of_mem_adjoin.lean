-- Prove2me | solution 1 for GlobalTheory.T.exists_D_eq_sum_smul_D_of_mem_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:57:41.927139+00:00
-- url     : https://prove2.me/submissions/2b3ee95e-432d-4b9b-89b2-80a9cad36f1a

import Mathlib
import Definitions.hex_59.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DadjCombination
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_04.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DadjCombinationStatement
import Theorems.hex_9b.hex_75.Thm_GlobalTheory_dadj_combination


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] (n : ℕ) (u : Fin n → F), ∀ v ∈ Algebra.adjoin k (Set.range u), ∃ c : Fin n → F, (∀ j, c j ∈ Algebra.adjoin k (Set.range u)) ∧ D k K (algebraMap F K v) = ∑ j, algebraMap F K (c j) • D k K (algebraMap F K (u j)) := by
  first | (exact @GlobalTheory.dadj_combination) | (exact GlobalTheory.dadj_combination) | (intros; apply GlobalTheory.dadj_combination  <;> assumption)
end _root_.GlobalTheory.T
