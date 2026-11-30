-- Prove2me | solution 1 for P2M_GlobalTheory_generic_freeness__a4725f454720
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:24:49.503546+00:00
-- url     : https://prove2.me/submissions/feabef7c-c127-40b3-955f-648908c622a1

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_19.hex_a4.Thm_GlobalTheory_free_of_chain
import Theorems.hex_b7.hex_af.Thm_GlobalTheory_exists_free_away
import Theorems.hex_85.hex_b2.Thm_GlobalTheory_exists_free_away_coker
import Theorems.hex_f0.hex_27.Thm_GlobalTheory_exists_awayMap_surjective_of_dense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GenericFreeness
namespace GlobalTheory
namespace generic_freeness
theorem _root_.solution.{u, v} (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] :
    (∀ (M : Type v) [AddCommGroup M] [Module R M] (F : ℕ → Submodule R M), Monotone F →
      ⨆ d, F d = ⊤ → Module.Free R (F 0) →
      (∀ d, Module.Free R (F (d + 1) ⧸ (F d).submoduleOf (F (d + 1)))) → Module.Free R M) ∧
    (∀ (S : Type v) [CommRing S] [Algebra R S] [Algebra.FiniteType R S] (M : Type v)
      [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Module.Finite S M],
      ∃ a : R, a ≠ 0 ∧ Module.Free (Localization.Away a) (LocalizedModule.Away a M)) ∧
    (∀ (A₀ A : Type v) [CommRing A₀] [Algebra R A₀] [Algebra.FiniteType R A₀]
      [CommRing A] [Algebra R A] [Algebra.FiniteType R A] (φ : A₀ →ₐ[R] A),
      (∃ a : R, a ≠ 0 ∧ Module.Free (Localization.Away a)
        (LocalizedModule.Away a (A ⧸ LinearMap.range φ.toLinearMap))) ∧
      ∀ D : Set (PrimeSpectrum R), Dense D →
        (∀ x ∈ D, Function.Surjective (Algebra.TensorProduct.map
          (AlgHom.id x.asIdeal.ResidueField x.asIdeal.ResidueField) φ)) →
        ∃ a : R, a ≠ 0 ∧
          Function.Surjective (Localization.awayMap (φ : A₀ →+* A) (algebraMap R A₀ a))) :=
  ⟨fun _ _ _ F hF htop h0 h => free_of_chain F hF htop h0 h,
    fun S _ _ _ M _ _ _ _ _ => exists_free_away R S M,
    fun _ _ _ _ _ _ _ _ φ => ⟨exists_free_away_coker φ,
      fun _ hD h => exists_awayMap_surjective_of_dense φ hD h⟩⟩
end generic_freeness
end GlobalTheory
