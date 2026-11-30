-- Prove2me | solution 1 for GlobalTheory.localization_pullback_square_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:57:10.568055+00:00
-- url     : https://prove2.me/submissions/c3059d9f-476f-4e6e-9a55-19fee23fec0e

import Mathlib
import Definitions.hex_53.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMkOfComp
import Definitions.hex_9d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationPreservesRingPullbackSquare
import Theorems.hex_36.hex_db.Thm_GlobalTheory_QuotientMapComposition_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {A R₀ A' B₀ : Type} [CommRing A] [CommRing R₀] [CommRing A'] [CommRing B₀]
    (φ : A →+* R₀) (ψ : A →+* A') (α : R₀ →+* B₀) (κ : A' →+* B₀) (hsq : α.comp φ = κ.comp ψ)
    (hinj : ∀ a, φ a = 0 → ψ a = 0 → a = 0) (hlift : ∀ r c, α r = κ c → ∃ a, φ a = r ∧ ψ a = c)
    (s : A) (LA LR LA' LB : Type) [CommRing LA] [CommRing LR] [CommRing LA'] [CommRing LB]
    [Algebra A LA] [Algebra R₀ LR] [Algebra A' LA'] [Algebra B₀ LB]
    [IsLocalization.Away s LA] [IsLocalization.Away (φ s) LR] [IsLocalization.Away (ψ s) LA']
    [IsLocalization.Away (α (φ s)) LB]
    (Φ : LA →+* LR) (Ψ : LA →+* LA') (Aα : LR →+* LB) (Kκ : LA' →+* LB)
    (hΦ : Φ.comp (algebraMap A LA) = (algebraMap R₀ LR).comp φ)
    (hΨ : Ψ.comp (algebraMap A LA) = (algebraMap A' LA').comp ψ)
    (hA : Aα.comp (algebraMap R₀ LR) = (algebraMap B₀ LB).comp α)
    (hK : Kκ.comp (algebraMap A' LA') = (algebraMap B₀ LB).comp κ) :
    (∀ t, Φ t = 0 → Ψ t = 0 → t = 0) ∧ ∀ a b, Aα a = Kκ b → ∃ t, Φ t = a ∧ Ψ t = b := by
  revert A R₀ A' B₀ LA LR LA' LB
  exact @_root_.GlobalTheory.QuotientMapComposition.main
end GlobalTheory
