-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.noMon_multideg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T10:18:43.197313+00:00
-- url     : https://prove2.me/submissions/ec920265-e1b6-40eb-9b22-721d60351f07

import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_ec.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_NoMonMultideg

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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
variable {Fr p hk nL}
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (mo : TV n' (m + 1) →₀ ℕ) (x : TL J nL r) :
    multideg (noMon Fr p hk nL mo) x = ∑ b : Fin K, mo (noVar Fr hk nL x b) / lowP Fr p x := rfl
end Formalism.MainNotions.Proposition5Numerics
