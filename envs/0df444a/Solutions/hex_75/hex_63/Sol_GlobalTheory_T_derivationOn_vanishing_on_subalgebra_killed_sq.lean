-- Prove2me | solution 1 for GlobalTheory.T.derivationOn_vanishing_on_subalgebra_killed_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:33:51.508467+00:00
-- url     : https://prove2.me/submissions/22aa610e-4dd4-478b-b9cf-ec83393fbdf2

import Mathlib
import Definitions.hex_ff.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnVanishingOnSubalgebraKilledSq
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_87.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnVanishingOnSubalgebraKilledSqStatement
import Theorems.hex_4b.hex_46.Thm_GlobalTheory_AlmostEt_derOn_killed_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A S M : Type) [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M] (B C : Subalgebra A S) (tr : S → S) (n : ℕ) (a b : Fin n → S) (e : S), IsTrData B C tr a b e → ∀ D : S → M, IsDerOn C D → (∀ β ∈ B, D β = 0) → ∀ x ∈ C, (e * e) • D x = 0 := by
  first | exact @GlobalTheory.AlmostEt.derOn_killed_sq | exact GlobalTheory.AlmostEt.derOn_killed_sq | (intros; apply GlobalTheory.AlmostEt.derOn_killed_sq <;> assumption)
end _root_.GlobalTheory.T
