-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.bigM_notin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T09:48:19.626885+00:00
-- url     : https://prove2.me/submissions/08d04896-4d80-4467-9705-af43d0724c8b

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
theorem _root_.solution (rho : TL J nL r × Fin (r + K) → ℕ) (bp : TL J nL r × Fin r →₀ ℕ) (bn : TL J nL r × Fin K →₀ ℕ)
    (w : TV n' (m + 1)) (hw : w ∉ Set.range (tvar Fr hk nL)) : bigM Fr p hk nL rho bp bn w = 0 := by
  rw [bigM]
  exact Finsupp.mapDomain_notin_range _ _ hw
end Formalism.MainNotions.Proposition5Numerics
