-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.omega_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:18:52.791337+00:00
-- url     : https://prove2.me/submissions/fb5642ac-3213-4a70-aa83-5c608b5b6d31

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Theorems.hex_85.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_isDerAtOne_iff
import Theorems.hex_3b.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_char_mem_of_isHT
import Theorems.hex_f7.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_isHT_iff_isDerAtOne
import Theorems.hex_73.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_mem_span_smul_top
import Theorems.hex_11.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_BT_OrderApi_dlogChar_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
open scoped TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
variable (Γ : QFGroup R T) {S : Scheme.{0}} {G : Over S} [GrpObj G] {x : Spec (CommRingCat.of R) ⟶ S}
  (i : Γ.G.left ⟶ G.left) {L : Type} [AddCommGroup L] [Module R L] (M : LieModel G x L) (N : ℕ)
namespace GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
theorem _root_.solution [Finite T] (j : Γ.G.left ⟶ Spec (CommRingCat.of (Γ.btOrder ⊤)))
    (hj : Γ.IsEmb (Γ.btOrder ⊤) j) :
    (∃ θ : Module.Dual R L →ₗ[R] omega (Γ.btOrder ⊤),
        (Function.Surjective θ ∧ ∀ (f : augIdeal (Γ.btOrder ⊤)) (w : Module.Dual R L),
          θ w = (augIdeal (Γ.btOrder ⊤)).toCotangent f ↔ Γ.IsDerAtOne i M N (f.1.1 : T → R) w) ∧
        (∀ w, θ w = 0 ↔ ∃ u, w = N • u) ∧
        ∀ (χ : T →* Rˣ) (w : Module.Dual R L), Γ.IsHT i M N χ w → θ w = dlogChar (Γ.btOrder ⊤) χ) ↔
      ∃ θ : OmegaMod R L N ≃ₗ[R] omega (Γ.btOrder ⊤), IsOmegaIso Γ i M N (Γ.btOrder ⊤) j θ := by
  constructor
  · rintro ⟨θ, ⟨hs, hd⟩, hk, hχ⟩
    have hker : Ideal.span {(N : R)} • (⊤ : Submodule R (Module.Dual R L)) = LinearMap.ker θ := by
      ext w
      rw [mem_span_smul_top, LinearMap.mem_ker, hk]
    let θ' : OmegaMod R L N ≃ₗ[R] omega (Γ.btOrder ⊤) :=
      (Submodule.quotEquivOfEq _ _ hker).trans (θ.quotKerEquivOfSurjective hs)
    have hθ : ∀ w, θ' (Submodule.Quotient.mk w) = θ w := fun w => rfl
    refine ⟨θ', fun w f => ?_, fun χ w => ⟨fun h => ⟨char_mem_of_isHT Γ i M N χ w h, ?_⟩, fun ⟨hm, h⟩ => ?_⟩⟩
    · rw [hθ, hd, isDerAtOne_iff Γ i M N j hj]
    · rw [hθ, hχ χ w h]
    · rw [hθ, OrderApi.dlogChar_of_mem _ _ hm, hd] at h
      exact (isHT_iff_isDerAtOne Γ i M N χ w).2 h
  · rintro ⟨θ, hd, hχ⟩
    refine ⟨θ.toLinearMap ∘ₗ Submodule.mkQ _, ⟨θ.surjective.comp (Submodule.mkQ_surjective _), fun f w => ?_⟩,
      fun w => ?_, fun χ w h => ((hχ χ w).1 h).2⟩
    · rw [isDerAtOne_iff Γ i M N j hj]
      exact hd w f
    · rw [← mem_span_smul_top (R := R), ← Submodule.Quotient.mk_eq_zero]
      exact θ.map_eq_zero_iff
end GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
