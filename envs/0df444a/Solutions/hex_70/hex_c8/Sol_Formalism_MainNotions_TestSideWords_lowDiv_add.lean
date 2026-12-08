-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.lowDiv_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T06:39:24.876613+00:00
-- url     : https://prove2.me/submissions/19302260-855f-49b5-ab26-e29655dc92ec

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
theorem _root_.solution {mo₁ mo₂ : TV n' (m + 1) →₀ ℕ} (h1 : LowDiv Fr p hk nL mo₁) (h2 : LowDiv Fr p hk nL mo₂) :
    LowDiv Fr p hk nL (mo₁ + mo₂) :=
  ⟨fun x a => by rw [Finsupp.add_apply]; exact dvd_add (h1.1 x a) (h2.1 x a),
   fun x b => by rw [Finsupp.add_apply]; exact dvd_add (h1.2 x b) (h2.2 x b)⟩
end Formalism.MainNotions.TestSideWords
