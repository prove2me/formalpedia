-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KaehlerPushout.kaehler_pushout_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:56:44.275382+00:00
-- url     : https://prove2.me/submissions/2d2ccc87-14e8-4ca9-8486-136a9edc3309

import Mathlib
import Definitions.hex_07.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KaehlerPushoutSplit
import Theorems.hex_40.hex_a0.Thm_GlobalTheory_CompanionTheory_KaehlerPushout_exists_retraction
import Theorems.hex_45.hex_5e.Thm_GlobalTheory_CompanionTheory_KaehlerPushout_range_sup_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KaehlerPushout
open KaehlerDifferential
namespace GlobalTheory.CompanionTheory.KaehlerPushout
theorem _root_.solution : ∀ (K A B R : Type) [CommRing K] [CommRing A] [CommRing B] [CommRing R] [Algebra K A] [Algebra K B] [Algebra K R] [Algebra A R] [Algebra B R] [IsScalarTower K A R] [IsScalarTower K B R] [Algebra.IsPushout K A B R], ∃ (r : Ω[R⁄K] →ₗ[R] R ⊗[A] Ω[A⁄K]) (π : Ω[R⁄K] →ₗ[R] R ⊗[B] Ω[B⁄K]), (∀ x, r (KaehlerDifferential.mapBaseChange K A R x) = x) ∧ (∀ y, r (KaehlerDifferential.mapBaseChange K B R y) = 0) ∧ (∀ x, π (KaehlerDifferential.mapBaseChange K A R x) = 0) ∧ (∀ y, π (KaehlerDifferential.mapBaseChange K B R y) = y) ∧ LinearMap.range (KaehlerDifferential.mapBaseChange K A R) ⊔ LinearMap.range (KaehlerDifferential.mapBaseChange K B R) = ⊤ := by
  intro K A B R _ _ _ _ _ _ _ _ _ _ _ h
  haveI hs : Algebra.IsPushout K B A R := h.symm
  obtain ⟨r, hr₁, hr₂⟩ := exists_retraction K A B R
  obtain ⟨π, hπ₁, hπ₂⟩ := exists_retraction K B A R
  exact ⟨r, π, hr₁, hr₂, hπ₂, hπ₁, range_sup_range K A B R⟩
end GlobalTheory.CompanionTheory.KaehlerPushout
