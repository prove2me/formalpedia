-- Prove2me | solution 1 for P2M_Formalism_MainNotions_WachCoordinates_Br_phiIt_smul__7a3918f2bf42
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:25:31.458922+00:00
-- url     : https://prove2.me/submissions/3f10eb5e-feb8-4694-8967-2783c424a40c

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
variable (L : Formalism.ExponentWindows.E.Lat Bs n V)
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (i : ZMod n) (k : ℕ) (a : PowerSeries O) (x : V) :
    L.phiIt i k (a • x) = (⇑Bs.φ)^[k] a • L.phiIt i k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Formalism.ExponentWindows.E.Lat.phiIt, ih, L.φ_semi, Function.iterate_succ_apply']
    rfl
end Formalism.MainNotions.WachCoordinates.Br
