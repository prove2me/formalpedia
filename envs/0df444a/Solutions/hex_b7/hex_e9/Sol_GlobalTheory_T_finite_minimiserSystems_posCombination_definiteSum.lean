-- Prove2me | solution 1 for GlobalTheory.T.finite_minimiserSystems_posCombination_definiteSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:09:44.099595+00:00
-- url     : https://prove2.me/submissions/dd469322-af3d-4cd4-9d40-e144b41251f0

import Mathlib
import Definitions.hex_5f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinimiserSystemsPosCombinationDefiniteSum
import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_82.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinimiserSystemsPosCombinationDefiniteSumStatement
import Theorems.hex_be.hex_70.Thm_GlobalTheory_Poinc_MinSysLat_finite_minimiser_systems_lat
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PolFan GlobalTheory.LocM
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Y : Type) [AddCommGroup Y] (n N : ℕ) [NeZero N] (eb : Y ≃ₗ[ℤ] (Fin n → ℤ)) (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ Y), (∀ j x y, γ j x y = γ j y x) → (∀ j y, 0 ≤ γ j y y) → (∀ x, x ≠ 0 → 0 < ∑ j, γ j x x) → ∃ S : Finset ((Fin n → ZMod N) → Y), ∀ (b : LinearMap.BilinForm ℤ Y) (k : ℕ) (cf : Fin m → ℕ), 0 < k → (∀ j, 0 < cf j) → k • b = ∑ j, cf j • γ j → ∀ μ : (Fin n → ZMod N) → Y, (∀ cl i, ((eb (μ cl) i : ℤ) : ZMod N) = cl i) → (∀ cl (α : Y), (∀ i, ((eb α i : ℤ) : ZMod N) = cl i) → b (μ cl) (μ cl) ≤ b α α) → μ ∈ S := by
  first | exact @GlobalTheory.Poinc.MinSysLat.finite_minimiser_systems_lat | exact GlobalTheory.Poinc.MinSysLat.finite_minimiser_systems_lat | (intros; apply GlobalTheory.Poinc.MinSysLat.finite_minimiser_systems_lat <;> assumption)
end _root_.GlobalTheory.T
