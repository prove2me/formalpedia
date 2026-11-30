-- Prove2me | solution 1 for GlobalTheory.FiniteLengthCommutant.finiteDimensional_of_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:58:14.470411+00:00
-- url     : https://prove2.me/submissions/94c93ddc-416d-47f7-b3be-c21d47a60dc9

import Mathlib
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteLengthCommutant
variable {R : Type} [Ring R] [Algebra ℂ R]
namespace GlobalTheory.FiniteLengthCommutant
theorem _root_.solution {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ A] [FiniteDimensional ℂ C] (f : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] C)
    (h : ∀ b, g b = 0 → ∃ a, f a = b) : FiniteDimensional ℂ B := by
  haveI : FiniteDimensional ℂ (LinearMap.ker g) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range f) fun b hb => h b hb
  haveI : IsNoetherian ℂ B := isNoetherian_of_range_eq_ker (LinearMap.ker g).subtype g (Submodule.range_subtype _)
  infer_instance
end GlobalTheory.FiniteLengthCommutant
