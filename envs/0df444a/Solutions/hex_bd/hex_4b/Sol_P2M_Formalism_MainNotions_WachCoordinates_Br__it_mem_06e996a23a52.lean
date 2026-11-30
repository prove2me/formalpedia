-- Prove2me | solution 1 for P2M_Formalism_MainNotions_WachCoordinates_Br__it_mem_06e996a23a52
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:43.644567+00:00
-- url     : https://prove2.me/submissions/f5dc717d-ce63-4a60-a02b-8cfe85b0bda6

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
import Theorems.hex_6a.hex_72.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br___mem_b3d7cbc63cdb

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
theorem _root_.solution (k : ℕ) {f : PowerSeries O} (hf : f ∈ PsM Bs) : (⇑Bs.φ)^[k] f ∈ PsM Bs := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact φ_mem ih
end Formalism.MainNotions.WachCoordinates.Br
