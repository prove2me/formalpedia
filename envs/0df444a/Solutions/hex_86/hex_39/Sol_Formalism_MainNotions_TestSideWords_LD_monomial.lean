-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.LD_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T06:38:54.789295+00:00
-- url     : https://prove2.me/submissions/916fd09e-8a5b-4039-91bc-85950db10d9b

import Definitions.hex_aa.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_PlaneCoeff
import Definitions.hex_3a.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TransportMon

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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.PlaneGramData Formalism.MainNotions.Pf14
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution {R : Type*} [CommSemiring R] (mo : TV n' (m + 1) →₀ ℕ) (c : R) (h : LowDiv Fr p hk nL mo) :
    LD Fr p hk nL (monomial mo c) := by
  intro mo' hmo
  rw [Finset.mem_singleton.mp (support_monomial_subset hmo)]
  exact h
end Formalism.MainNotions.TestSideWords
