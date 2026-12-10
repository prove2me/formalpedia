-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.inLow_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T06:06:55.587081+00:00
-- url     : https://prove2.me/submissions/9dab3be5-51d9-46a0-bec4-8442be5d6200

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.Tr
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution (rho : TL J nL r × Fin (r + K) → ℕ) (mo : TV n' (m + 1) →₀ ℕ) :
    InLow Fr p hk nL rho mo ↔ ∀ x c, mo (aVar Fr hk nL x c) % lowP Fr p x = rho (x, c) := by
  constructor
  · intro h x c
    exact Fin.addCases (motive := fun c => mo (aVar Fr hk nL x c) % lowP Fr p x = rho (x, c))
      (fun a => h.1 x a) (fun b => h.2 x b) c
  · intro h
    exact ⟨fun x a => h x _, fun x b => h x _⟩
end Formalism.MainNotions.PairMembershipBlocks.Tr
