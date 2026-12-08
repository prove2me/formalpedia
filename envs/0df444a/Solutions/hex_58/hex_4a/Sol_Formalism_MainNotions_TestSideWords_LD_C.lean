-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.LD_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:07:10.61062+00:00
-- url     : https://prove2.me/submissions/842925a7-2f0b-4660-9c8e-b7ca585173fc

import Definitions.hex_aa.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_PlaneCoeff
import Definitions.hex_3a.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TransportMon
import Theorems.hex_c4.hex_92.Thm_Formalism_MainNotions_TestSideWords_lowDiv_zero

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
theorem _root_.solution {R : Type*} [CommSemiring R] (c : R) : LD Fr p hk nL (C c : MvPolynomial (TV n' (m + 1)) R) := by
  intro mo hmo
  rw [mem_support_iff, coeff_C] at hmo
  split_ifs at hmo with h0
  · subst h0
    exact lowDiv_zero Fr p hk nL
  · exact absurd rfl hmo
end Formalism.MainNotions.TestSideWords
