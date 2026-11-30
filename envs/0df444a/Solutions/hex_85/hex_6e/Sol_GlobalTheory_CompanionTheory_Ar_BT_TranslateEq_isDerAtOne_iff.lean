-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.isDerAtOne_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:06:19.39644+00:00
-- url     : https://prove2.me/submissions/d4a1a858-6f21-419a-9752-54c170082976

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Theorems.hex_7f.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_sec_zero
import Theorems.hex_42.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_valAt_pullSec
import Theorems.hex_83.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_hasValues_pullSec
import Theorems.hex_96.hex_75.Thm_P2M_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_valAt_sub__e4f87701593f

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
    (hj : Γ.IsEmb (Γ.btOrder ⊤) j) (f : augIdeal (Γ.btOrder ⊤)) (w : Module.Dual R L) :
    Γ.IsDerAtOne i M N (f.1.1 : T → R) w ↔ ∀ e : L, ∃ v, IsRedTan Γ i M N e v ∧
      valSpec (B := DualNumber (R ⧸ Ideal.span {(N : R)})) (v ≫ j) (f : Γ.btOrder ⊤) =
        TrivSqZeroExt.inr (Ideal.Quotient.mk (Ideal.span {(N : R)}) (w e)) := by
  have h1 : (f.1.1 : T → R) 1 = 0 := f.2
  constructor
  · rintro ⟨s, hs, h⟩ e
    obtain ⟨v, h₁, h₂, h₃⟩ := h e
    refine ⟨v, ⟨h₁, h₂⟩, ?_⟩
    rw [h1, map_zero, TrivSqZeroExt.inl_zero, zero_add] at h₃
    rw [← h₃]
    have hz : s - pullSec j f.1 = 0 := sec_zero Γ _ fun t => by
      rw [valAt_sub', hs t, hasValues_pullSec Γ hj f.1 t, sub_self]
    rw [sub_eq_zero.1 hz, valAt_pullSec]
  · intro h
    refine ⟨pullSec j f.1, hasValues_pullSec Γ hj f.1, fun e => ?_⟩
    obtain ⟨v, ⟨h₁, h₂⟩, h₃⟩ := h e
    refine ⟨v, h₁, h₂, ?_⟩
    rw [h1, map_zero, TrivSqZeroExt.inl_zero, zero_add, valAt_pullSec, h₃]
end GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
