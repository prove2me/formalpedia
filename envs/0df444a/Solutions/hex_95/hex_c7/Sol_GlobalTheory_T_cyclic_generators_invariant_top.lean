-- Prove2me | solution 1 for GlobalTheory.T.cyclic_generators_invariant_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:34:10.301134+00:00
-- url     : https://prove2.me/submissions/2ea7b285-da20-432f-ad78-2fcf4242ca68

import Mathlib
import Definitions.hex_e9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CyclicGeneratorsInvariantTop
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_ca.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CyclicGeneratorsInvariantTopStatement
import Theorems.hex_c7.hex_34.Thm_GlobalTheory_DetInv_exists_generators_of_charpoly_eq_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] (n e N : ℕ) (t T : Matrix (Fin n) (Fin n) k) (h : Polynomial k), 0 < e → h.Monic → h.Separable → t * T = T * t → t ^ e = 0 → (∀ x, t *ᵥ x = 0 → ∃ y, x = t ^ (e - 1) *ᵥ y) → (∀ x, ∃ y, Polynomial.aeval T h *ᵥ x = t *ᵥ y) → T.charpoly = h ^ (e * N) → ∃ x : Fin N → Fin n → k, ∀ U : Submodule k (Fin n → k), (∀ i, x i ∈ U) → (∀ z ∈ U, t *ᵥ z ∈ U) → (∀ z ∈ U, T *ᵥ z ∈ U) → U = ⊤ := by
  first | exact @GlobalTheory.DetInv.exists_generators_of_charpoly_eq_pow | exact GlobalTheory.DetInv.exists_generators_of_charpoly_eq_pow | (intros; apply GlobalTheory.DetInv.exists_generators_of_charpoly_eq_pow <;> assumption)
end _root_.GlobalTheory.T
