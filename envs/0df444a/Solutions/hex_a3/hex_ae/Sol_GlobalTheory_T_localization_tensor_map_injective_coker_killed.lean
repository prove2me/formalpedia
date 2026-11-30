-- Prove2me | solution 1 for GlobalTheory.T.localization_tensor_map_injective_coker_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:41:36.225023+00:00
-- url     : https://prove2.me/submissions/8c8ddf97-29fe-4ca8-afa1-ebe9aee622bb

import Mathlib
import Definitions.hex_d9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationTensorMapInjectiveCokerKilled
import Mathlib
import Definitions.hex_ec.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationTensorMapInjectiveCokerKilledStatement
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_localization_map_injective_coker_killed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R A B : Type) [CommRing R] [IsDomain R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (p : Ideal R) [p.IsPrime] (ψ : A →ₐ[R] B), Function.Injective ψ → ∀ s : R, s ≠ 0 → (∀ b : B, s • b ∈ ψ.range) → Function.Injective (Algebra.TensorProduct.map (AlgHom.id (Localization.AtPrime p) (Localization.AtPrime p)) ψ) ∧ algebraMap R (Localization.AtPrime p) s ≠ 0 ∧ ∀ y : Localization.AtPrime p ⊗[R] B, algebraMap R (Localization.AtPrime p) s • y ∈ (Algebra.TensorProduct.map (AlgHom.id (Localization.AtPrime p) (Localization.AtPrime p)) ψ).range := by
  first | exact @GlobalTheory.localization_map_injective_coker_killed | exact GlobalTheory.localization_map_injective_coker_killed | (intros; apply GlobalTheory.localization_map_injective_coker_killed <;> assumption)
end _root_.GlobalTheory.T
