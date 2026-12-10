-- Prove2me | solution 1 for GlobalTheory.T.perfect_pairing_dual_symplectic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:12:52.098924+00:00
-- url     : https://prove2.me/submissions/7a99854d-0473-48fc-b35f-bcf6838932c5

import Mathlib
import Definitions.hex_fe.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectPairingDualSymplectic
import Mathlib
import Definitions.hex_59.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectPairingDualSymplecticStatement
import Theorems.hex_a1.hex_13.Thm_GlobalTheory_AnnIso_pairing_vanishes_of_annihilator_isotropic
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    (N : Type 1) [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (g : ℕ),
    Module.Finite R N → Module.Projective R N → (∀ P : PrimeSpectrum R, Module.rankAtStalk N P = 2 * g) →
    ∀ b : M →ₗ[R] M →ₗ[R] R, b.IsPerfPair →
    ∀ φ : Module.Dual R N →ₗ[R] Module.Dual R N →ₗ[R] R,
      (∀ (x y : Module.Dual R N) (u v : M), (∀ w, x (e w) = b w u) → (∀ w, y (e w) = b w v) →
        φ x y = b u v) →
    ∀ S : Submodule R N, (∃ S' : Submodule R N, IsCompl S S') →
      (∀ P : PrimeSpectrum R, Module.rankAtStalk S P = g) →
      (∀ x y : Module.Dual R N, (∀ c ∈ S, x c = 0) → (∀ c ∈ S, y c = 0) → φ x y = 0) →
      ∀ u v : M, e u ∈ S → e v ∈ S → b u v = 0 := by
  first | exact @GlobalTheory.AnnIso.pairing_vanishes_of_annihilator_isotropic | exact GlobalTheory.AnnIso.pairing_vanishes_of_annihilator_isotropic | (intros; apply GlobalTheory.AnnIso.pairing_vanishes_of_annihilator_isotropic <;> assumption)
end _root_.GlobalTheory.T
