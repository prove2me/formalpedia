-- Prove2me | solution 1 for GlobalTheory.T.exists_finite_depth_two_hull_of_etale_punctured_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:29:01.769155+00:00
-- url     : https://prove2.me/submissions/e8ec7e9e-f5be-47dd-9621-4546b25d479e

import Mathlib
import Definitions.hex_39.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDepthTwoHullOfEtalePuncturedSpectrum
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_1e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDepthTwoHullOfEtalePuncturedSpectrumStatement
import Theorems.hex_62.hex_42.Thm_GlobalTheory_exists_finite_depth_two_hull_of_etale_off_closed_point


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Type) [CommRing S] [IsRegularLocalRing S], 2 ≤ ringKrullDim S → ∀ (A : Type) [CommRing A] [Algebra S A] [Module.Finite S A], ReciprocityTheory.CA.ModDepthGE S A 1 → (∀ (p : Ideal S) [p.IsPrime], p ≠ maximalIdeal S → Algebra.Etale (Localization.AtPrime p) (TensorProduct S (Localization.AtPrime p) A)) → ∃ (A' : Type) (_ : CommRing A') (_ : Algebra S A'), Module.Finite S A' ∧ ∃ ι : A →ₐ[S] A', Function.Injective ι ∧ ReciprocityTheory.CA.ModDepthGE S A' 2 ∧ (∀ (p : Ideal S) [p.IsPrime], p ≠ maximalIdeal S → Algebra.Etale (Localization.AtPrime p) (TensorProduct S (Localization.AtPrime p) A')) ∧ ∃ k : ℕ, ∀ x ∈ maximalIdeal S ^ k, ∀ y : A', x • y ∈ ι.range := by
  first | exact @GlobalTheory.exists_finite_depth_two_hull_of_etale_off_closed_point | exact GlobalTheory.exists_finite_depth_two_hull_of_etale_off_closed_point | (intros; apply GlobalTheory.exists_finite_depth_two_hull_of_etale_off_closed_point <;> assumption)
end _root_.GlobalTheory.T
