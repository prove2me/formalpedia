-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.zpEquiv_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:35:34.586195+00:00
-- url     : https://prove2.me/submissions/3f33057f-ccd5-4f9c-8eab-68d86a497a27

import Definitions.hex_7f.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_TeichOnto
import Definitions.hex_ad.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfUTieRec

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Module IsLocalRing Formalism.MainNotions.N.Ln03
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p = q) (x : ℤ_[q]) :
    (zpEquiv h.symm x).valuation = x.valuation := by
  subst h
  rfl
end Formalism.MainNotions.N.Ln03.Pf
