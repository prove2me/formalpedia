-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.hn_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:25:07.837982+00:00
-- url     : https://prove2.me/submissions/deb9d719-0e46-4b03-8fd4-8ecb6e0710d1

import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_56.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfArcChoices

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.MainNotions.WachCoordinates
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution {n j : ℕ} {ty : ZMod n → LT} {cuts : Finset (ZMod n)} {arcLen : ZMod n → ℕ}
    (hCu : CutsOK n j ty cuts arcLen) {c : ZMod n} (hc : c ∈ (cutsOf hCu).cuts) :
    (cutsOf hCu).ell c ≤ n :=
  (cutsOf hCu).ell_le c hc
end Formalism.MainNotions.N.Ln03.Pf
