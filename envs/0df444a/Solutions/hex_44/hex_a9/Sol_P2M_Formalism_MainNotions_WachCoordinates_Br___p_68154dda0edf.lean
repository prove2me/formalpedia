-- Prove2me | solution 1 for P2M_Formalism_MainNotions_WachCoordinates_Br___p_68154dda0edf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:18:57.094673+00:00
-- url     : https://prove2.me/submissions/817d9715-7e38-4dae-ae5a-3506355079c8

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {O : Type} [CommRing O] {Bs : Formalism.ExponentWindows.E.Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (s : ℕ) : Bs.φ (Bs.p s) = Bs.p (s + 1) := by
  rw [Formalism.ExponentWindows.E.Base.p, Formalism.ExponentWindows.E.Base.p, Function.iterate_succ_apply']
end Formalism.MainNotions.WachCoordinates.Br
