-- Prove2me | solution 1 for GlobalTheory.exists_ringOfIntegers_smul_mem_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:05:30.874147+00:00
-- url     : https://prove2.me/submissions/e41ade47-222b-408f-9443-f1559d819264

import Mathlib
import Definitions.hex_d0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreMore
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanIntersectionSubspace
import Theorems.hex_a9.hex_75.Thm_GlobalTheory_ScalarMultipleInSpan_exists_smul_mem_of_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {K : Type} [Field K] [NumberField K] {r : ℕ}
    (E : Submodule (𝓞 K) (Fin r → K)) {v : Fin r → K}
    (hv : v ∈ Submodule.span K (E : Set (Fin r → K))) : ∃ d : 𝓞 K, d ≠ 0 ∧ d • v ∈ E := by
  first
  | exact @_root_.GlobalTheory.ScalarMultipleInSpan.exists_smul_mem_of_mem_span
  | exact _root_.GlobalTheory.ScalarMultipleInSpan.exists_smul_mem_of_mem_span
  | (apply _root_.GlobalTheory.ScalarMultipleInSpan.exists_smul_mem_of_mem_span <;> assumption)
  | (intros; apply _root_.GlobalTheory.ScalarMultipleInSpan.exists_smul_mem_of_mem_span <;> assumption)
  | (intros; apply @_root_.GlobalTheory.ScalarMultipleInSpan.exists_smul_mem_of_mem_span <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.ScalarMultipleInSpan.exists_smul_mem_of_mem_span ..)
end GlobalTheory
