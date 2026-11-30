-- Prove2me | solution 1 for GlobalTheory.exists_pos_nat_smul_mem_of_span_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:05:56.634972+00:00
-- url     : https://prove2.me/submissions/7179b9b2-af7b-4e47-a6cb-cc16a90de5cc

import Mathlib
import Definitions.hex_d3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIsIntegral
import Definitions.hex_a3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosNatSmulMemOfSpanningNumberFieldLattice
import Theorems.hex_04.hex_d9.Thm_GlobalTheory_NatMultipleIntegral_exists_nat_smul_mem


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
theorem _root_.solution (E : Type) [Field E] [NumberField E] (r : ℕ)
    (Λ : Submodule (NumberField.RingOfIntegers E) (Fin r → E))
    (h : Submodule.span E (Λ : Set (Fin r → E)) = ⊤) (v : Fin r → E) :
    ∃ q : ℕ, 0 < q ∧ (q : E) • v ∈ Λ := by
  first
  | exact @_root_.GlobalTheory.NatMultipleIntegral.exists_nat_smul_mem
  | exact _root_.GlobalTheory.NatMultipleIntegral.exists_nat_smul_mem
  | (apply _root_.GlobalTheory.NatMultipleIntegral.exists_nat_smul_mem <;> assumption)
  | (intros; apply _root_.GlobalTheory.NatMultipleIntegral.exists_nat_smul_mem <;> assumption)
  | (intros; apply @_root_.GlobalTheory.NatMultipleIntegral.exists_nat_smul_mem <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.NatMultipleIntegral.exists_nat_smul_mem ..)
end GlobalTheory
