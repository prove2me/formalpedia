-- Prove2me | solution 1 for GlobalTheory.FiniteHermitian.exists_orthonormal_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:27:19.174497+00:00
-- url     : https://prove2.me/submissions/420f51bd-35d5-4d34-b7de-e386105b61b9

import Mathlib
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthonormalBasisUnimodularHermitianLocalRi
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalOfFinite
import Theorems.hex_27.hex_3d.Thm_GlobalTheory_FiniteHermitian_hasOrthonormal_of_finite
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.FiniteHermitian
namespace GlobalTheory.FiniteHermitian
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] [Finite R] (s : R →+* R), (∀ x, s (s x) = x) → (∃ τ : R, τ + s τ = 1) → (∀ u : R, IsUnit u → s u = u → ∃ x : R, s x * x = u) → ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) R), (Q.map s).transpose = Q → IsUnit Q → ∃ a : GL (Fin n) R, (a.1.map s).transpose * Q * a.1 = 1 := by
  intro R _ _ s hs hτ hn n Q hQ hu
  obtain ⟨a, ha⟩ := hasOrthonormal_of_finite _ R rfl s hs hτ hn n Q hQ hu
  have : IsUnit a := IsUnit.of_mul_eq_one_right _ ha
  exact ⟨this.unit, by rw [IsUnit.unit_spec]; exact ha⟩
end GlobalTheory.FiniteHermitian
