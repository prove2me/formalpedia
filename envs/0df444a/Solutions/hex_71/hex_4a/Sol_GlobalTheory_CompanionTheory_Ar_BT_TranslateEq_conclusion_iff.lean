-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.conclusion_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:27:55.918708+00:00
-- url     : https://prove2.me/submissions/df71c16d-18f3-414e-bca6-0b88d106f9f5

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Theorems.hex_ba.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_isHomEmb_of_isEmb
import Theorems.hex_a6.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_omega_iff
import Theorems.hex_dd.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_endo_iff
import Theorems.hex_38.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_tensor_iff
import Theorems.hex_b6.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_isTensorOrder_of_cover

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
namespace GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
theorem _root_.solution [Finite T] (Γ : QFGroup R T) {S : Scheme.{0}} (G : Over S) [GrpObj G]
    (x : Spec (CommRingCat.of R) ⟶ S) (N : ℕ) (i : Γ.G.left ⟶ G.left) (hi : Γ.IsTorsionAlong G x N i) :
    (IsHopfOrder (Γ.btOrder ⊤) ∧
    (∃ j : Γ.G.left ⟶ Spec (CommRingCat.of (Γ.btOrder ⊤)), Γ.IsEmb (Γ.btOrder ⊤) j ∧ IsOpenImmersion j ∧
      Γ.TranslatesCover (Γ.btOrder ⊤) j ⊤ ∧ (IsProper (pullback.snd G.hom x) → IsIso j)) ∧
    (IsUnit (N : R) → Γ.btOrder ⊤ = ⊤) ∧
    (∀ (a : G ⟶ G) [IsMonHom a] (α : T →* T), (∀ t, (Γ.pt (α t)).left ≫ i = (Γ.pt t).left ≫ i ≫ a.left) →
      ∀ f ∈ Γ.btOrder ⊤, (fun t => f (α t)) ∈ Γ.btOrder ⊤) ∧
    (∀ (R' : Type) [CommRing R'] [IsDomain R'] [Algebra R R'] (Γ' : QFGroup R' T) (F : Γ'.G.left ⟶ Γ.G.left),
      Γ'.IsBaseChange Γ (algebraMap R R') F →
      ∃ e : R' ⊗[R] (Γ.btOrder ⊤) ≃ₐ[R'] Γ'.btOrder ⊤,
        ∀ (a : Γ.btOrder ⊤) (t : T), (e (1 ⊗ₜ a)).1 t = algebraMap R R' (a.1 t)) ∧
    ∀ (L : Type) [AddCommGroup L] [Module R L] (M : LieModel G x L),
      ∃ θ : Module.Dual R L →ₗ[R] omega (Γ.btOrder ⊤),
        (Function.Surjective θ ∧ ∀ (f : augIdeal (Γ.btOrder ⊤)) (w : Module.Dual R L),
          θ w = (augIdeal (Γ.btOrder ⊤)).toCotangent f ↔ Γ.IsDerAtOne i M N (f.1.1 : T → R) w) ∧
        (∀ w, θ w = 0 ↔ ∃ u, w = N • u) ∧
        ∀ (χ : T →* Rˣ) (w : Module.Dual R L), Γ.IsHT i M N χ w → θ w = dlogChar (Γ.btOrder ⊤) χ) ↔
    Conclusion Γ G x N i := by
  constructor
  · rintro ⟨h1, ⟨j, hj, ho, hc, hp⟩, h3, h4, h5, h6⟩
    exact ⟨h1, ⟨j, hj, ho, isHomEmb_of_isEmb Γ _ j hj, hc, hp,
      fun L _ _ M => (omega_iff Γ i M N j hj).1 (h6 L M)⟩, h3, (endo_iff Γ hi _).1 h4,
      fun R' _ _ _ _ Γ' F hF => (tensor_iff _ _).1 (h5 R' Γ' F hF)⟩
  · rintro ⟨h1, ⟨j, hj, ho, -, hc, hp, h6⟩, h3, h4, -⟩
    exact ⟨h1, ⟨j, hj, ho, hc, hp⟩, h3, (endo_iff Γ hi _).2 h4,
      fun R' _ _ _ Γ' F hF => (tensor_iff _ _).2 (isTensorOrder_of_cover Γ j hj ho hc R' Γ' F hF),
      fun L _ _ M => (omega_iff Γ i M N j hj).2 (h6 L M)⟩
end GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
