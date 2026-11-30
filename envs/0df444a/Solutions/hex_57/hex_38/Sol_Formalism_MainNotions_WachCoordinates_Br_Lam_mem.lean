-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.Lam_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:02:05.531546+00:00
-- url     : https://prove2.me/submissions/915601e7-938f-41c3-9c97-f8cdab656c65

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
import Theorems.hex_43.hex_da.Thm_Formalism_MainNotions_WachCoordinates_Br_p_mem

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
theorem _root_.solution (H : ℕ → ℕ) (ell : ℕ) : Formalism.ExponentWindows.abelian₂ Bs.p H ell ∈ PsM Bs :=
  Submonoid.prod_mem _ fun s _ => pow_mem (p_mem s) _
end Formalism.MainNotions.WachCoordinates.Br
